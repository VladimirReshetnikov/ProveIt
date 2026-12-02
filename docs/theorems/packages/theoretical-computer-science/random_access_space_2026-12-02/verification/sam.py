"""Single-access machines, pagings, visits and entry records.

This module is an executable model of Section 3 of the paper.  Everything is
kept at the level of explicit bit patterns, because the uniqueness statement
of the round lemma is a statement about bit strings Y in {0,1}^g.

A single-access machine (for one fixed public input and one fixed cap T) has
  * controllers: bit patterns in [0, 2^s);
  * an address map   addr : controllers -> [0, A);
  * a transition     delta: controllers x cells -> controllers x cells;
  * a halting test on controllers (halting controllers are absorbing);
  * an initial controller and an initial memory.
All maps are total on every bit pattern.
"""

from __future__ import annotations

from typing import Callable, Dict, List, Sequence, Tuple


class SAM:
    """A single-access machine instance (public input and cap T fixed)."""

    def __init__(self, *, s: int, w: int, A: int, T: int, c0: int,
                 addr: Callable[[int], int],
                 delta: Callable[[int, int], Tuple[int, int]],
                 halted: Callable[[int], bool],
                 init_cell: Callable[[int], int],
                 name: str = "sam"):
        self.s, self.w, self.A, self.T = s, w, A, T
        self.c0 = c0
        self._addr, self._delta, self._halted = addr, delta, halted
        self.init_cell = init_cell
        self.name = name
        self.tb = max(1, T.bit_length())           # bits of the time stamp
        self.sigma = s + self.tb + 1                # record length

    # --- total maps -----------------------------------------------------
    def addr(self, c: int) -> int:
        a = self._addr(c)
        assert 0 <= a < self.A
        return a

    def step(self, c: int, m: int) -> Tuple[int, int]:
        """One step with the absorbing convention for halted controllers."""
        if self._halted(c):
            return c, m
        c2, m2 = self._delta(c, m)
        assert 0 <= c2 < (1 << self.s) and 0 <= m2 < (1 << self.w)
        return c2, m2

    def halted(self, c: int) -> bool:
        return self._halted(c)

    # --- records ----------------------------------------------------------
    def enc(self, c: int, t: int, f: int) -> int:
        """Canonical encoding of a record (controller, time, final flag)."""
        assert 0 <= c < (1 << self.s) and 0 <= t <= self.T and f in (0, 1)
        return (c << (self.tb + 1)) | (t << 1) | f

    def dec(self, pat: int) -> Tuple[int, int, int]:
        """Total decoding.  Deliberately NOT injective: time stamps above T
        are clamped to T.  The predicates therefore have to compare bit
        patterns, not decoded records (see the proof of the round lemma)."""
        f = pat & 1
        t = (pat >> 1) & ((1 << self.tb) - 1)
        c = (pat >> (self.tb + 1)) & ((1 << self.s) - 1)
        return c, min(t, self.T), f

    # --- direct execution ---------------------------------------------------
    def run(self) -> Tuple[List[int], List[int], Dict[int, int]]:
        """Direct execution for T steps.

        Returns (controllers c_0..c_T, addresses a_0..a_{T-1}, final memory).
        """
        mem: Dict[int, int] = {}
        cs = [self.c0]
        addrs = []
        c = self.c0
        for _ in range(self.T):
            a = self.addr(c)
            m = mem.get(a, self.init_cell(a))
            c, m2 = self.step(c, m)
            mem[a] = m2
            addrs.append(a)
            cs.append(c)
        return cs, addrs, mem


class Paging:
    """A partition of the address space into pages of at most q cells."""

    def __init__(self, N: int, page_of: Callable[[int], int],
                 cells: Callable[[int], Sequence[int]]):
        self.N = N
        self.page_of = page_of
        self._cells = cells
        self._cache: Dict[int, Tuple[int, ...]] = {}

    def cells(self, B: int) -> Tuple[int, ...]:
        if B not in self._cache:
            self._cache[B] = tuple(self._cells(B))
        return self._cache[B]

    def idx(self, a: int) -> int:
        return self.cells(self.page_of(a)).index(a)

    @staticmethod
    def aligned(A: int, q: int) -> "Paging":
        N = -(-A // q)
        return Paging(N, lambda a: a // q,
                      lambda B: [a for a in range(B * q, min(A, (B + 1) * q))])


def run_on_page(M: SAM, P: Paging, B: int, rec: int,
                u: Tuple[int, ...]) -> Tuple[int, Tuple[int, ...]]:
    """The local map Run_B of the paper.

    `rec` is a record pattern whose decoded controller addresses page B and
    whose final flag is 0.  `u` is the content of page B.  Returns the
    canonical pattern of the next entry record and the new page content.
    Total: terminates after at most T iterations for every argument.
    """
    c, t, _f = M.dec(rec)
    cells = P.cells(B)
    u = list(u)
    while True:
        if t >= M.T:
            return M.enc(c, M.T, 1), tuple(u)
        a = M.addr(c)
        if P.page_of(a) != B:
            return M.enc(c, t, 0), tuple(u)
        i = cells.index(a)
        c, u[i] = M.step(c, u[i])
        t += 1


def record_page(M: SAM, P: Paging, rec: int) -> int:
    """Page addressed by a record, or -1 for a record with the final flag."""
    c, _t, f = M.dec(rec)
    return -1 if f else P.page_of(M.addr(c))


def true_records(M: SAM, P: Paging, count: int):
    """Entry records r_0..r_count and the number V of visits, from a direct run."""
    cs, addrs, _ = M.run()
    pages = [P.page_of(a) for a in addrs]
    starts = [0] + [t for t in range(1, M.T) if pages[t] != pages[t - 1]]
    V = len(starts)
    recs = [M.enc(cs[t], t, 0) for t in starts]
    final = M.enc(cs[M.T], M.T, 1)
    recs = (recs + [final] * (count + 1))[:count + 1]
    return recs, V, starts


def page_content_at(M: SAM, P: Paging, B: int, time: int) -> Tuple[int, ...]:
    """Content of page B after `time` steps of the direct run."""
    mem: Dict[int, int] = {}
    c = M.c0
    for _ in range(time):
        a = M.addr(c)
        m = mem.get(a, M.init_cell(a))
        c, m2 = M.step(c, m)
        mem[a] = m2
    return tuple(mem.get(a, M.init_cell(a)) for a in P.cells(B))


# ---------------------------------------------------------------------------
# Example machines
# ---------------------------------------------------------------------------

def tiny_tape_machine(T: int, rule_seed: int, cells: int = 4, states: int = 2,
                      tape_init: Sequence[int] = ()) -> SAM:
    """A one-tape machine on a ring of `cells` binary cells.

    Controller = (state, head position); the transition table is generated
    from `rule_seed`, so that many different machines are exercised.  One
    state value is halting when states > 2.
    """
    import random
    rng = random.Random(rule_seed)
    pos_bits = max(1, (cells - 1).bit_length())
    st_bits = max(1, (states - 1).bit_length())
    table = {}
    for q in range(1 << st_bits):
        for b in (0, 1):
            table[(q, b)] = (rng.randrange(states), rng.randrange(2),
                             rng.choice((-1, 0, 1)))
    halting = states - 1 if states > 2 else None

    def unpack(c):
        return c >> pos_bits, (c & ((1 << pos_bits) - 1)) % cells

    def addr(c):
        return unpack(c)[1]

    def delta(c, m):
        q, p = unpack(c)
        q2, b2, mv = table[(q, m & 1)]
        return (q2 << pos_bits) | ((p + mv) % cells), b2

    def halted(c):
        return halting is not None and unpack(c)[0] == halting

    init = list(tape_init) + [0] * cells
    return SAM(s=st_bits + pos_bits, w=1, A=cells, T=T, c0=0, addr=addr,
               delta=delta, halted=halted, init_cell=lambda a: init[a],
               name=f"tape(seed={rule_seed})")


# --- a small word RAM ---------------------------------------------------------
# Instructions (register indices are 0..NREG-1):
#   ("li",  i, const)        R_i := const
#   ("add", i, j, k)         R_i := R_j + R_k  (mod 2^w)
#   ("sub", i, j, k)         R_i := R_j - R_k  (mod 2^w)
#   ("mul", i, j, k)         R_i := R_j * R_k  (mod 2^w)
#   ("load", i, j)           R_i := M[R_j]
#   ("store", i, j)          M[R_j] := R_i
#   ("jlt", j, k, target)    if R_j < R_k goto target
#   ("jmp", target)
#   ("halt",)

def word_ram(program: Sequence[tuple], *, w: int, nreg: int, T: int,
             memory: Sequence[int], name: str = "ram") -> SAM:
    """A word RAM as a single-access machine.

    Controller = (program counter, registers).  A step executes one
    instruction; load/store access M[R_j], every other instruction accesses
    cell 0 without changing it.
    """
    pcb = max(1, (len(program) - 1).bit_length())
    mask = (1 << w) - 1
    A = 1 << w
    mem0 = list(memory)

    def unpack(c):
        regs = []
        for _ in range(nreg):
            regs.append(c & mask)
            c >>= w
        return c % len(program), regs

    def pack(pc, regs):
        c = pc
        for r in reversed(regs):
            c = (c << w) | r
        return c

    def addr(c):
        pc, regs = unpack(c)
        ins = program[pc]
        if ins[0] in ("load", "store"):
            return regs[ins[2]]
        return 0

    def halted(c):
        pc, _ = unpack(c)
        return program[pc][0] == "halt"

    def delta(c, m):
        pc, regs = unpack(c)
        ins = program[pc]
        op = ins[0]
        nxt = pc + 1
        if op == "li":
            regs[ins[1]] = ins[2] & mask
        elif op == "add":
            regs[ins[1]] = (regs[ins[2]] + regs[ins[3]]) & mask
        elif op == "sub":
            regs[ins[1]] = (regs[ins[2]] - regs[ins[3]]) & mask
        elif op == "mul":
            regs[ins[1]] = (regs[ins[2]] * regs[ins[3]]) & mask
        elif op == "load":
            regs[ins[1]] = m
        elif op == "store":
            m = regs[ins[1]]
        elif op == "jlt":
            if regs[ins[1]] < regs[ins[2]]:
                nxt = ins[3]
        elif op == "jmp":
            nxt = ins[1]
        else:
            raise ValueError(op)
        return pack(nxt % len(program), regs), m

    return SAM(s=pcb + nreg * w, w=w, A=A, T=T, c0=pack(0, [0] * nreg),
               addr=addr, delta=delta, halted=halted,
               init_cell=lambda a: mem0[a] if a < len(mem0) else 0, name=name)


def pointer_chase_program(steps_reg_const: int):
    """Follow M[p] pointers and accumulate a checksum into cell 1.

    R0 = pointer, R1 = counter, R2 = limit, R3 = one, R4 = accumulator,
    R5 = address of the output cell.
    """
    return [
        ("li", 0, 2),                  # 0: p := 2
        ("li", 1, 0),                  # 1: i := 0
        ("li", 2, steps_reg_const),    # 2: limit
        ("li", 3, 1),                  # 3: one
        ("li", 4, 0),                  # 4: acc
        ("li", 5, 1),                  # 5: output address
        ("jlt", 1, 2, 8),              # 6: while i < limit
        ("jmp", 13),                   # 7:
        ("load", 0, 0),                # 8:   p := M[p]
        ("add", 4, 4, 0),              # 9:   acc += p
        ("store", 4, 5),               # 10:  M[1] := acc
        ("add", 1, 1, 3),              # 11:  i += 1
        ("jmp", 6),                    # 12:
        ("halt",),                     # 13:
    ]


def insertion_sort_program(n: int, base: int):
    """Sort M[base .. base+n-1] in place.

    R0=i, R1=j, R2=key, R3=tmp, R4=one, R5=base+n, R6=j-1, R7=base.
    """
    return [
        ("li", 4, 1),            # 0
        ("li", 5, base + n),     # 1
        ("li", 7, base),         # 2
        ("li", 0, base + 1),     # 3   i := base+1
        ("jlt", 0, 5, 6),        # 4   while i < base+n
        ("jmp", 21),             # 5
        ("load", 2, 0),          # 6     key := M[i]
        ("li", 3, 0),            # 7
        ("add", 1, 0, 3),        # 8     j := i
        ("jlt", 7, 1, 11),       # 9     while base < j
        ("jmp", 18),             # 10
        ("sub", 6, 1, 4),        # 11      R6 := j-1
        ("load", 3, 6),          # 12      tmp := M[j-1]
        ("jlt", 2, 3, 15),       # 13      if key < tmp: shift
        ("jmp", 18),             # 14
        ("store", 3, 1),         # 15      M[j] := tmp
        ("sub", 1, 1, 4),        # 16      j := j-1
        ("jmp", 9),              # 17
        ("store", 2, 1),         # 18    M[j] := key
        ("add", 0, 0, 4),        # 19    i := i+1
        ("jmp", 4),              # 20
        ("halt",),               # 21
    ]


def grid_walker(T: int, side: int, rule_seed: int) -> SAM:
    """A single-head machine on a two-dimensional side x side torus."""
    import random
    rng = random.Random(rule_seed)
    states = 4
    pb = max(1, (side - 1).bit_length())
    table = {}
    for q in range(states):
        for b in (0, 1):
            table[(q, b)] = (rng.randrange(states), rng.randrange(2),
                             rng.choice(((1, 0), (-1, 0), (0, 1), (0, -1))))

    def unpack(c):
        y = (c & ((1 << pb) - 1)) % side
        x = ((c >> pb) & ((1 << pb) - 1)) % side
        return (c >> (2 * pb)) % states, x, y

    def addr(c):
        _q, x, y = unpack(c)
        return x * side + y

    def delta(c, m):
        q, x, y = unpack(c)
        q2, b2, (dx, dy) = table[(q, m & 1)]
        return (q2 << (2 * pb)) | (((x + dx) % side) << pb) | ((y + dy) % side), b2

    return SAM(s=2 + 2 * pb, w=1, A=side * side, T=T, c0=0, addr=addr,
               delta=delta, halted=lambda c: False,
               init_cell=lambda a: (a * 7 + 3) % 5 % 2, name="grid")
