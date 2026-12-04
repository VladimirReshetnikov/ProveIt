//! ActedFusionSpineDeque (AFSD): Unified Fully Persistent Catenable Deque in Rust.
//!
//! Synthesizes five catenable-sequence designs:
//!   1. FusionSpineDeque   : B-ary Fredman-Willard Fusion Nodes (B = Theta(log^(1/5) n))
//!                           with exact 2-pass SWAR O(1) routing ->
//!                           O(log min(i, n - i) / log log n) worst-case indexing.
//!   2. SpineFingerTree    : Spine-bootstrapped 2-3 finger-tree spines + O(1)-unpackable
//!                           Compound nodes -> O(1) amortized push/pop and
//!                           O(log^(1/5) n) amortized catenation.
//!   3. APFT               : Involutive monoid actions (Z_2 x A) over dualized monoidal
//!                           summaries (size, fwd, rev) -> O(1) reverse, apply_all,
//!                           measure_all, and O(log n / log log n) worst-case query_range
//!                           for arbitrary non-commutative, non-invertible monoids via
//!                           prefix/suffix summaries + O(B) internal segment tree at LCA.
//!   4. CDFR               : Dual Mersenne-prime (2^61 - 1, 2^31 - 1) bidirectional
//!                           polynomial fingerprints -> O(1) equals w.h.p. and
//!                           O(log n / log log n) substring_equals & is_palindrome.
//!   5. Prism Sequences    : Drop-in backing sequence accelerating Prism push/pop from
//!                           O(q r log n) to O(q r) amortized and index to O(log n / log log n).
//!
//! Zero external crates, zero `unsafe`, thread-safe persistence via `Arc`.

#![forbid(unsafe_code)]

use std::sync::Arc;

// ============================================================================
// Part 1: Dualized Monoid & Involutive Action Algebra (from APFT)
// ============================================================================

/// Dualized summary `(size, fwd, rev)` supporting non-commutative monoids
/// and O(1) reversal.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DualSummary<M> {
    pub size: usize,
    pub fwd: M,
    pub rev: M,
}

/// Associative monoid `(M, combine, identity)` with monoid action `A` on
/// elements `Elem` and summaries `Measure`.
pub trait ActedMonoid: Clone + Send + Sync + 'static {
    type Elem: Clone + Send + Sync;
    type Measure: Clone + PartialEq + Send + Sync;
    type Action: Clone + PartialEq + Send + Sync;

    fn m_id(&self) -> Self::Measure;
    fn m_combine(&self, l: &Self::Measure, r: &Self::Measure) -> Self::Measure;
    fn m_elem(&self, x: &Self::Elem) -> Self::Measure;

    fn a_id(&self) -> Self::Action;
    /// `a_compose(outer, inner)`: apply `inner` first, then `outer`.
    fn a_compose(&self, outer: &Self::Action, inner: &Self::Action) -> Self::Action;
    fn a_apply_elem(&self, act: &Self::Action, x: &Self::Elem) -> Self::Elem;
    /// Apply action to a summary of `size` elements.
    fn a_apply_summary(&self, act: &Self::Action, size: usize, m: &Self::Measure) -> Self::Measure;

    fn dual_id(&self) -> DualSummary<Self::Measure> {
        let id = self.m_id();
        DualSummary {
            size: 0,
            fwd: id.clone(),
            rev: id,
        }
    }

    fn dual_elem(&self, x: &Self::Elem) -> DualSummary<Self::Measure> {
        let mx = self.m_elem(x);
        DualSummary {
            size: 1,
            fwd: mx.clone(),
            rev: mx,
        }
    }

    fn dual_combine(
        &self,
        l: &DualSummary<Self::Measure>,
        r: &DualSummary<Self::Measure>,
    ) -> DualSummary<Self::Measure> {
        if l.size == 0 {
            return r.clone();
        }
        if r.size == 0 {
            return l.clone();
        }
        DualSummary {
            size: l.size + r.size,
            fwd: self.m_combine(&l.fwd, &r.fwd),
            rev: self.m_combine(&r.rev, &l.rev),
        }
    }

    fn dual_apply_tag(
        &self,
        rev: bool,
        act: &Self::Action,
        d: &DualSummary<Self::Measure>,
    ) -> DualSummary<Self::Measure> {
        if d.size == 0 {
            return d.clone();
        }
        let (mut f, mut r) = if rev {
            (d.rev.clone(), d.fwd.clone())
        } else {
            (d.fwd.clone(), d.rev.clone())
        };
        if *act != self.a_id() {
            f = self.a_apply_summary(act, d.size, &f);
            r = self.a_apply_summary(act, d.size, &r);
        }
        DualSummary {
            size: d.size,
            fwd: f,
            rev: r,
        }
    }

    fn tag_compose(
        &self,
        rev_out: bool,
        act_out: &Self::Action,
        rev_in: bool,
        act_in: &Self::Action,
    ) -> (bool, Self::Action) {
        (rev_out ^ rev_in, self.a_compose(act_out, act_in))
    }
}

// ---- Built-in Monoids ------------------------------------------------------

/// Sum monoid with affine range action `x -> a * x + b`.
#[derive(Clone, Copy, Debug, Default)]
pub struct AffineSumMonoid;

impl ActedMonoid for AffineSumMonoid {
    type Elem = i128;
    type Measure = i128;
    type Action = (i128, i128);

    fn m_id(&self) -> i128 {
        0
    }
    fn m_combine(&self, l: &i128, r: &i128) -> i128 {
        l + r
    }
    fn m_elem(&self, x: &i128) -> i128 {
        *x
    }
    fn a_id(&self) -> (i128, i128) {
        (1, 0)
    }
    fn a_compose(&self, o: &(i128, i128), i: &(i128, i128)) -> (i128, i128) {
        (o.0 * i.0, o.0 * i.1 + o.1)
    }
    fn a_apply_elem(&self, act: &(i128, i128), x: &i128) -> i128 {
        act.0 * x + act.1
    }
    fn a_apply_summary(&self, act: &(i128, i128), size: usize, s: &i128) -> i128 {
        act.0 * s + act.1 * (size as i128)
    }
}

/// Dual Mersenne-prime polynomial fingerprint monoid (from CDFR):
/// `P1 = 2^61 - 1`, `P2 = 2^31 - 1`.
#[derive(Clone, Copy, Debug, Default)]
pub struct CdfrFingerprintMonoid;

pub const CDFR_P1: u64 = (1u64 << 61) - 1;
pub const CDFR_P2: u64 = (1u64 << 31) - 1;
pub const CDFR_BASE1: u64 = 1_315_423_911;
pub const CDFR_BASE2: u64 = 2_654_435_761;

fn pow_mod(base: u64, mut exp: usize, modulus: u64) -> u64 {
    let mut res: u128 = 1;
    let mut b: u128 = (base % modulus) as u128;
    let m: u128 = modulus as u128;
    while exp > 0 {
        if (exp & 1) == 1 {
            res = (res * b) % m;
        }
        b = (b * b) % m;
        exp >>= 1;
    }
    res as u64
}

impl ActedMonoid for CdfrFingerprintMonoid {
    type Elem = u64;
    type Measure = (usize, u64, u64);
    type Action = ();

    fn m_id(&self) -> (usize, u64, u64) {
        (0, 0, 0)
    }
    fn m_combine(&self, l: &(usize, u64, u64), r: &(usize, u64, u64)) -> (usize, u64, u64) {
        if l.0 == 0 {
            return *r;
        }
        if r.0 == 0 {
            return *l;
        }
        let p1 = pow_mod(CDFR_BASE1, r.0, CDFR_P1) as u128;
        let p2 = pow_mod(CDFR_BASE2, r.0, CDFR_P2) as u128;
        let h1 = ((l.1 as u128) * p1 + (r.1 as u128)) % (CDFR_P1 as u128);
        let h2 = ((l.2 as u128) * p2 + (r.2 as u128)) % (CDFR_P2 as u128);
        (l.0 + r.0, h1 as u64, h2 as u64)
    }
    fn m_elem(&self, x: &u64) -> (usize, u64, u64) {
        let v = x.wrapping_add(1);
        (1, v % CDFR_P1, v % CDFR_P2)
    }
    fn a_id(&self) {}
    fn a_compose(&self, _o: &(), _i: &()) {}
    fn a_apply_elem(&self, _act: &(), x: &u64) -> u64 {
        *x
    }
    fn a_apply_summary(&self, _act: &(), _size: usize, m: &(usize, u64, u64)) -> (usize, u64, u64) {
        *m
    }
}

// ============================================================================
// Part 2: Exact 2-Pass SWAR FusionRouter + O(B) Prefix/Suffix/LCA Range Table
// ============================================================================

/// Fixed-width 512-bit unsigned word supporting O(1) SWAR operations for up to
/// `k <= 22` keys (`B <= 11`, `(r + 1) * k <= 484 <= 512` bits) with zero overflow.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct Bits512([u64; 8]);

impl Bits512 {
    const fn zero() -> Self {
        Bits512([0; 8])
    }

    fn bitor_shifted(&mut self, val: u64, shift: usize) {
        let word = shift / 64;
        let bit = shift % 64;
        if word < 8 {
            self.0[word] |= val << bit;
            if bit != 0 && word + 1 < 8 {
                self.0[word + 1] |= val >> (64 - bit);
            }
        }
    }

    fn mul_u64(&self, rhs: u64) -> Self {
        let mut out = [0u64; 8];
        let mut carry: u128 = 0;
        let r = rhs as u128;
        for i in 0..8 {
            let prod = (self.0[i] as u128) * r + carry;
            out[i] = prod as u64;
            carry = prod >> 64;
        }
        Bits512(out)
    }

    fn wrapping_sub(&self, rhs: &Self) -> Self {
        let mut out = [0u64; 8];
        let mut borrow = false;
        for i in 0..8 {
            let (d1, b1) = self.0[i].overflowing_sub(rhs.0[i]);
            let (d2, b2) = d1.overflowing_sub(if borrow { 1 } else { 0 });
            out[i] = d2;
            borrow = b1 || b2;
        }
        Bits512(out)
    }

    fn bitand(&self, rhs: &Self) -> Self {
        let mut out = [0u64; 8];
        for i in 0..8 {
            out[i] = self.0[i] & rhs.0[i];
        }
        Bits512(out)
    }

    fn trailing_zeros(&self) -> Option<usize> {
        for i in 0..8 {
            if self.0[i] != 0 {
                return Some(i * 64 + self.0[i].trailing_zeros() as usize);
            }
        }
        None
    }
}

#[inline]
fn bit_length_usize(x: usize) -> usize {
    if x == 0 {
        0
    } else {
        (usize::BITS - x.leading_zeros()) as usize
    }
}

#[inline]
fn extract_sketch(x: usize, dist_bits: &[usize]) -> u64 {
    let mut sk: u64 = 0;
    for (i, &b) in dist_bits.iter().enumerate() {
        if ((x >> b) & 1) != 0 {
            sk |= 1u64 << i;
        }
    }
    sk
}

/// Exact O(1) SWAR FusionRouter augmented with:
///   - `pref[j]` = summary of children `0..j` (O(1) non-LCA prefix query)
///   - `suff[j]` = summary of children `j..k` (O(1) non-LCA suffix query)
///   - `seg[1..2*k]` = iterative segment tree for O(log B) = O(log log n) LCA query
#[derive(Clone)]
struct FusionRangeNode<M: Clone> {
    keys: Vec<usize>,
    dist_bits: Vec<usize>,
    r: usize,
    packed_sketches: Bits512,
    ones_mask: Bits512,
    guard_mask: Bits512,
    k: usize,
    pref: Vec<DualSummary<M>>,
    suff: Vec<DualSummary<M>>,
    seg: Vec<DualSummary<M>>,
}

impl<M: Clone> FusionRangeNode<M> {
    fn build<AM: ActedMonoid<Measure = M>>(summaries: &[DualSummary<M>], am: &AM) -> Self {
        let k = summaries.len();
        assert!(k >= 1, "FusionRangeNode requires at least 1 child");
        let mut keys = Vec::with_capacity(k);
        let mut acc = 0usize;
        for s in summaries {
            acc += s.size;
            keys.push(acc);
        }

        let (dist_bits, r, packed, ones, guards) = if k == 1 {
            let mut one = Bits512::zero();
            one.bitor_shifted(1, 0);
            (Vec::new(), 0usize, one, one, one)
        } else {
            let mut bvec = Vec::with_capacity(k - 1);
            for j in 0..(k - 1) {
                bvec.push(bit_length_usize(keys[j] ^ keys[j + 1]) - 1);
            }
            bvec.sort_unstable();
            bvec.dedup();
            let r_val = bvec.len();
            let field = r_val + 1;
            let mut p = Bits512::zero();
            let mut o = Bits512::zero();
            let mut g = Bits512::zero();
            for (j, &k_val) in keys.iter().enumerate() {
                let sk = extract_sketch(k_val, &bvec);
                let shift = j * field;
                p.bitor_shifted((1u64 << r_val) | sk, shift);
                o.bitor_shifted(1, shift);
                g.bitor_shifted(1, shift + r_val);
            }
            (bvec, r_val, p, o, g)
        };

        let mut pref = Vec::with_capacity(k + 1);
        pref.push(am.dual_id());
        for s in summaries {
            let next = am.dual_combine(pref.last().unwrap(), s);
            pref.push(next);
        }

        let mut suff = vec![am.dual_id(); k + 1];
        for j in (0..k).rev() {
            suff[j] = am.dual_combine(&summaries[j], &suff[j + 1]);
        }

        let mut seg = vec![am.dual_id(); 2 * k];
        for j in 0..k {
            seg[k + j] = summaries[j].clone();
        }
        for j in (1..k).rev() {
            seg[j] = am.dual_combine(&seg[2 * j], &seg[2 * j + 1]);
        }

        FusionRangeNode {
            keys,
            dist_bits,
            r,
            packed_sketches: packed,
            ones_mask: ones,
            guard_mask: guards,
            k,
            pref,
            suff,
            seg,
        }
    }

    #[inline]
    fn total(&self) -> &DualSummary<M> {
        &self.pref[self.k]
    }

    #[inline]
    fn swar_rank(&self, sketch_val: u64) -> usize {
        let prod = self.ones_mask.mul_u64(sketch_val);
        let diff = self
            .packed_sketches
            .wrapping_sub(&prod)
            .bitand(&self.guard_mask);
        match diff.trailing_zeros() {
            None => self.k,
            Some(lsb_pos) => lsb_pos / (self.r + 1),
        }
    }

    fn route(&self, q: usize) -> (usize, usize) {
        if self.k == 1 {
            return (0, q);
        }
        let sk_q = extract_sketch(q, &self.dist_bits);
        let j0 = self.swar_rank(sk_q);
        let best_key = if j0 == 0 {
            self.keys[0]
        } else if j0 >= self.k {
            self.keys[self.k - 1]
        } else {
            let k_lo = self.keys[j0 - 1];
            let k_hi = self.keys[j0];
            if (q ^ k_lo) < (q ^ k_hi) {
                k_lo
            } else {
                k_hi
            }
        };

        if q == best_key {
            let idx = if j0 < self.k && self.keys[j0] == q {
                j0
            } else {
                j0 - 1
            };
            let j = idx + 1;
            return (j, q - self.keys[j - 1]);
        }

        let c = bit_length_usize(q ^ best_key) - 1;
        let high_mask = if c + 1 >= usize::BITS as usize {
            0usize
        } else {
            !((1usize << (c + 1)) - 1)
        };
        let j = if ((q >> c) & 1) != 0 {
            let q_adj = (q & high_mask) | ((1usize << c) - 1);
            self.swar_rank(extract_sketch(q_adj, &self.dist_bits) + 1)
        } else {
            let q_adj = (q & high_mask) | (1usize << c);
            self.swar_rank(extract_sketch(q_adj, &self.dist_bits))
        };
        let prev = if j > 0 { self.keys[j - 1] } else { 0 };
        (j, q - prev)
    }

    fn range_summary<AM: ActedMonoid<Measure = M>>(
        &self,
        lo: usize,
        hi: usize,
        am: &AM,
    ) -> DualSummary<M> {
        if lo >= hi {
            return am.dual_id();
        }
        if lo == 0 {
            return self.pref[hi].clone();
        }
        if hi == self.k {
            return self.suff[lo].clone();
        }
        let mut res_l = am.dual_id();
        let mut res_r = am.dual_id();
        let mut l = lo + self.k;
        let mut r = hi + self.k;
        while l < r {
            if (l & 1) == 1 {
                res_l = am.dual_combine(&res_l, &self.seg[l]);
                l += 1;
            }
            if (r & 1) == 1 {
                r -= 1;
                res_r = am.dual_combine(&self.seg[r], &res_r);
            }
            l >>= 1;
            r >>= 1;
        }
        am.dual_combine(&res_l, &res_r)
    }
}

// ============================================================================
// Part 3: Lightweight Persistent 2-3 Spine Tree with DualSummary
// ============================================================================

#[derive(Clone)]
enum SpineItem<AM: ActedMonoid> {
    Level(Arc<ALevel<AM>>),
    Node(Arc<SNode<AM>>),
}

impl<AM: ActedMonoid> SpineItem<AM> {
    fn levels(&self) -> usize {
        match self {
            SpineItem::Level(_) => 1,
            SpineItem::Node(n) => n.levels,
        }
    }

    fn dual(&self) -> &DualSummary<AM::Measure> {
        match self {
            SpineItem::Level(l) => &l.dual,
            SpineItem::Node(n) => &n.dual,
        }
    }

    fn into_level(self) -> Arc<ALevel<AM>> {
        match self {
            SpineItem::Level(l) => l,
            SpineItem::Node(_) => unreachable!("expected SpineItem::Level"),
        }
    }

    fn into_node(self) -> Arc<SNode<AM>> {
        match self {
            SpineItem::Node(n) => n,
            SpineItem::Level(_) => unreachable!("expected SpineItem::Node"),
        }
    }
}

#[derive(Clone)]
struct SNode<AM: ActedMonoid> {
    levels: usize,
    dual: DualSummary<AM::Measure>,
    items: Vec<SpineItem<AM>>,
}

#[derive(Clone)]
enum STree<AM: ActedMonoid> {
    Empty,
    Single {
        levels: usize,
        dual: DualSummary<AM::Measure>,
        elem: SpineItem<AM>,
    },
    Deep {
        levels: usize,
        dual: DualSummary<AM::Measure>,
        pr: Vec<SpineItem<AM>>,
        mid: Arc<STree<AM>>,
        sf: Vec<SpineItem<AM>>,
    },
}

fn s_empty<AM: ActedMonoid>() -> Arc<STree<AM>> {
    Arc::new(STree::Empty)
}

fn s_meas<AM: ActedMonoid>(t: &STree<AM>, am: &AM) -> (usize, DualSummary<AM::Measure>) {
    match t {
        STree::Empty => (0, am.dual_id()),
        STree::Single { levels, dual, .. } => (*levels, dual.clone()),
        STree::Deep { levels, dual, .. } => (*levels, dual.clone()),
    }
}

fn s_digit_meas<AM: ActedMonoid>(
    d: &[SpineItem<AM>],
    am: &AM,
) -> (usize, DualSummary<AM::Measure>) {
    let mut lv = 0usize;
    let mut acc = am.dual_id();
    for x in d {
        lv += x.levels();
        acc = am.dual_combine(&acc, x.dual());
    }
    (lv, acc)
}

fn s_mk_node<AM: ActedMonoid>(items: Vec<SpineItem<AM>>, am: &AM) -> SpineItem<AM> {
    let (levels, dual) = s_digit_meas(&items, am);
    SpineItem::Node(Arc::new(SNode {
        levels,
        dual,
        items,
    }))
}

fn s_mk_deep<AM: ActedMonoid>(
    pr: Vec<SpineItem<AM>>,
    mid: Arc<STree<AM>>,
    sf: Vec<SpineItem<AM>>,
    am: &AM,
) -> Arc<STree<AM>> {
    let (l1, d1) = s_digit_meas(&pr, am);
    let (l2, d2) = s_meas(&mid, am);
    let (l3, d3) = s_digit_meas(&sf, am);
    let d12 = am.dual_combine(&d1, &d2);
    let dual = am.dual_combine(&d12, &d3);
    Arc::new(STree::Deep {
        levels: l1 + l2 + l3,
        dual,
        pr,
        mid,
        sf,
    })
}

fn s_push_l_item<AM: ActedMonoid>(
    t: &Arc<STree<AM>>,
    x: SpineItem<AM>,
    am: &AM,
) -> Arc<STree<AM>> {
    match t.as_ref() {
        STree::Empty => Arc::new(STree::Single {
            levels: x.levels(),
            dual: x.dual().clone(),
            elem: x,
        }),
        STree::Single { elem, .. } => s_mk_deep(vec![x], s_empty(), vec![elem.clone()], am),
        STree::Deep { pr, mid, sf, .. } => {
            if pr.len() < 4 {
                let mut npr = Vec::with_capacity(pr.len() + 1);
                npr.push(x);
                npr.extend(pr.iter().cloned());
                s_mk_deep(npr, Arc::clone(mid), sf.clone(), am)
            } else {
                let npr = vec![x, pr[0].clone()];
                let nd = s_mk_node(vec![pr[1].clone(), pr[2].clone(), pr[3].clone()], am);
                let nmid = s_push_l_item(mid, nd, am);
                s_mk_deep(npr, nmid, sf.clone(), am)
            }
        }
    }
}

fn s_push_r_item<AM: ActedMonoid>(
    t: &Arc<STree<AM>>,
    x: SpineItem<AM>,
    am: &AM,
) -> Arc<STree<AM>> {
    match t.as_ref() {
        STree::Empty => Arc::new(STree::Single {
            levels: x.levels(),
            dual: x.dual().clone(),
            elem: x,
        }),
        STree::Single { elem, .. } => s_mk_deep(vec![elem.clone()], s_empty(), vec![x], am),
        STree::Deep { pr, mid, sf, .. } => {
            if sf.len() < 4 {
                let mut nsf = Vec::with_capacity(sf.len() + 1);
                nsf.extend(sf.iter().cloned());
                nsf.push(x);
                s_mk_deep(pr.clone(), Arc::clone(mid), nsf, am)
            } else {
                let nd = s_mk_node(vec![sf[0].clone(), sf[1].clone(), sf[2].clone()], am);
                let nmid = s_push_r_item(mid, nd, am);
                let nsf = vec![sf[3].clone(), x];
                s_mk_deep(pr.clone(), nmid, nsf, am)
            }
        }
    }
}

fn s_push_l<AM: ActedMonoid>(
    t: &Arc<STree<AM>>,
    lvl: Arc<ALevel<AM>>,
    am: &AM,
) -> Arc<STree<AM>> {
    s_push_l_item(t, SpineItem::Level(lvl), am)
}

fn s_push_r<AM: ActedMonoid>(
    t: &Arc<STree<AM>>,
    lvl: Arc<ALevel<AM>>,
    am: &AM,
) -> Arc<STree<AM>> {
    s_push_r_item(t, SpineItem::Level(lvl), am)
}

fn s_from_digit<AM: ActedMonoid>(d: &[SpineItem<AM>], am: &AM) -> Arc<STree<AM>> {
    let mut t = s_empty();
    for x in d {
        t = s_push_r_item(&t, x.clone(), am);
    }
    t
}

fn s_pop_l_item<AM: ActedMonoid>(t: &Arc<STree<AM>>, am: &AM) -> (SpineItem<AM>, Arc<STree<AM>>) {
    match t.as_ref() {
        STree::Empty => panic!("s_pop_l on empty spine"),
        STree::Single { elem, .. } => (elem.clone(), s_empty()),
        STree::Deep { pr, mid, sf, .. } => {
            let head = pr[0].clone();
            if pr.len() > 1 {
                (head, s_mk_deep(pr[1..].to_vec(), Arc::clone(mid), sf.clone(), am))
            } else if matches!(mid.as_ref(), STree::Empty) {
                (head, s_from_digit(sf, am))
            } else {
                let (nd_item, nm) = s_pop_l_item(mid, am);
                let nd = nd_item.into_node();
                (head, s_mk_deep(nd.items.clone(), nm, sf.clone(), am))
            }
        }
    }
}

fn s_pop_r_item<AM: ActedMonoid>(t: &Arc<STree<AM>>, am: &AM) -> (Arc<STree<AM>>, SpineItem<AM>) {
    match t.as_ref() {
        STree::Empty => panic!("s_pop_r on empty spine"),
        STree::Single { elem, .. } => (s_empty(), elem.clone()),
        STree::Deep { pr, mid, sf, .. } => {
            let tail = sf[sf.len() - 1].clone();
            if sf.len() > 1 {
                (
                    s_mk_deep(pr.clone(), Arc::clone(mid), sf[..sf.len() - 1].to_vec(), am),
                    tail,
                )
            } else if matches!(mid.as_ref(), STree::Empty) {
                (s_from_digit(pr, am), tail)
            } else {
                let (nm, nd_item) = s_pop_r_item(mid, am);
                let nd = nd_item.into_node();
                (s_mk_deep(pr.clone(), nm, nd.items.clone(), am), tail)
            }
        }
    }
}

fn s_pop_l<AM: ActedMonoid>(t: &Arc<STree<AM>>, am: &AM) -> (Arc<ALevel<AM>>, Arc<STree<AM>>) {
    let (item, rest) = s_pop_l_item(t, am);
    (item.into_level(), rest)
}

fn s_pop_r<AM: ActedMonoid>(t: &Arc<STree<AM>>, am: &AM) -> (Arc<STree<AM>>, Arc<ALevel<AM>>) {
    let (rest, item) = s_pop_r_item(t, am);
    (rest, item.into_level())
}

fn s_nodes<AM: ActedMonoid>(xs: &[SpineItem<AM>], am: &AM) -> Vec<SpineItem<AM>> {
    let n = xs.len();
    let mut i = 0;
    let mut out = Vec::new();
    while n - i > 4 {
        out.push(s_mk_node(
            vec![xs[i].clone(), xs[i + 1].clone(), xs[i + 2].clone()],
            am,
        ));
        i += 3;
    }
    match n - i {
        2 => out.push(s_mk_node(vec![xs[i].clone(), xs[i + 1].clone()], am)),
        3 => out.push(s_mk_node(
            vec![xs[i].clone(), xs[i + 1].clone(), xs[i + 2].clone()],
            am,
        )),
        4 => {
            out.push(s_mk_node(vec![xs[i].clone(), xs[i + 1].clone()], am));
            out.push(s_mk_node(vec![xs[i + 2].clone(), xs[i + 3].clone()], am));
        }
        _ => unreachable!("s_nodes expects >= 2 items"),
    }
    out
}

fn s_app3<AM: ActedMonoid>(
    t1: &Arc<STree<AM>>,
    mid: &[SpineItem<AM>],
    t2: &Arc<STree<AM>>,
    am: &AM,
) -> Arc<STree<AM>> {
    match (t1.as_ref(), t2.as_ref()) {
        (STree::Empty, _) => {
            let mut r = Arc::clone(t2);
            for x in mid.iter().rev() {
                r = s_push_l_item(&r, x.clone(), am);
            }
            r
        }
        (_, STree::Empty) => {
            let mut r = Arc::clone(t1);
            for x in mid {
                r = s_push_r_item(&r, x.clone(), am);
            }
            r
        }
        (STree::Single { elem, .. }, _) => {
            let mut r = Arc::clone(t2);
            for x in mid.iter().rev() {
                r = s_push_l_item(&r, x.clone(), am);
            }
            s_push_l_item(&r, elem.clone(), am)
        }
        (_, STree::Single { elem, .. }) => {
            let mut r = Arc::clone(t1);
            for x in mid {
                r = s_push_r_item(&r, x.clone(), am);
            }
            s_push_r_item(&r, elem.clone(), am)
        }
        (
            STree::Deep {
                pr: pr1,
                mid: m1,
                sf: sf1,
                ..
            },
            STree::Deep {
                pr: pr2,
                mid: m2,
                sf: sf2,
                ..
            },
        ) => {
            let mut comb = Vec::with_capacity(sf1.len() + mid.len() + pr2.len());
            comb.extend(sf1.iter().cloned());
            comb.extend(mid.iter().cloned());
            comb.extend(pr2.iter().cloned());
            let new_mid = s_app3(m1, &s_nodes(&comb, am), m2, am);
            s_mk_deep(pr1.clone(), new_mid, sf2.clone(), am)
        }
    }
}

fn s_concat<AM: ActedMonoid>(
    t1: &Arc<STree<AM>>,
    t2: &Arc<STree<AM>>,
    am: &AM,
) -> Arc<STree<AM>> {
    s_app3(t1, &[], t2, am)
}

fn s_deep_l<AM: ActedMonoid>(
    pr: Vec<SpineItem<AM>>,
    mid: Arc<STree<AM>>,
    sf: Vec<SpineItem<AM>>,
    am: &AM,
) -> Arc<STree<AM>> {
    if !pr.is_empty() {
        return s_mk_deep(pr, mid, sf, am);
    }
    if matches!(mid.as_ref(), STree::Empty) {
        return s_from_digit(&sf, am);
    }
    let (nd_item, nm) = s_pop_l_item(&mid, am);
    let nd = nd_item.into_node();
    s_mk_deep(nd.items.clone(), nm, sf, am)
}

fn s_deep_r<AM: ActedMonoid>(
    pr: Vec<SpineItem<AM>>,
    mid: Arc<STree<AM>>,
    sf: Vec<SpineItem<AM>>,
    am: &AM,
) -> Arc<STree<AM>> {
    if !sf.is_empty() {
        return s_mk_deep(pr, mid, sf, am);
    }
    if matches!(mid.as_ref(), STree::Empty) {
        return s_from_digit(&pr, am);
    }
    let (nm, nd_item) = s_pop_r_item(&mid, am);
    let nd = nd_item.into_node();
    s_mk_deep(pr, nm, nd.items.clone(), am)
}

fn s_split_size_item<AM: ActedMonoid>(
    target: usize,
    acc: usize,
    t: &Arc<STree<AM>>,
    am: &AM,
) -> (Arc<STree<AM>>, SpineItem<AM>, Arc<STree<AM>>) {
    match t.as_ref() {
        STree::Empty => panic!("s_split_size on empty spine"),
        STree::Single { elem, .. } => (s_empty(), elem.clone(), s_empty()),
        STree::Deep { pr, mid, sf, .. } => {
            let ps = s_digit_meas(pr, am).1.size;
            if acc + ps > target {
                let mut cur = acc;
                for (i, x) in pr.iter().enumerate() {
                    if cur + x.dual().size > target {
                        return (
                            s_from_digit(&pr[..i], am),
                            x.clone(),
                            s_deep_l(pr[i + 1..].to_vec(), Arc::clone(mid), sf.clone(), am),
                        );
                    }
                    cur += x.dual().size;
                }
            }
            let ms = s_meas(mid, am).1.size;
            if acc + ps + ms > target {
                let (ml, xs_item, mr) = s_split_size_item(target, acc + ps, mid, am);
                let xs = xs_item.into_node();
                let mut cur = acc + ps + s_meas(&ml, am).1.size;
                for (i, x) in xs.items.iter().enumerate() {
                    if cur + x.dual().size > target {
                        return (
                            s_deep_r(pr.clone(), ml, xs.items[..i].to_vec(), am),
                            x.clone(),
                            s_deep_l(xs.items[i + 1..].to_vec(), mr, sf.clone(), am),
                        );
                    }
                    cur += x.dual().size;
                }
            }
            let mut cur = acc + ps + ms;
            for (i, x) in sf.iter().enumerate() {
                if cur + x.dual().size > target {
                    return (
                        s_deep_r(pr.clone(), Arc::clone(mid), sf[..i].to_vec(), am),
                        x.clone(),
                        s_from_digit(&sf[i + 1..], am),
                    );
                }
                cur += x.dual().size;
            }
            unreachable!("s_split_size target out of bounds")
        }
    }
}

fn s_split_size<AM: ActedMonoid>(
    target: usize,
    t: &Arc<STree<AM>>,
    am: &AM,
) -> (Arc<STree<AM>>, Arc<ALevel<AM>>, Arc<STree<AM>>) {
    let (l, item, r) = s_split_size_item(target, 0, t, am);
    (l, item.into_level(), r)
}

fn s_split_levels_item<AM: ActedMonoid>(
    k: usize,
    acc: usize,
    t: &Arc<STree<AM>>,
    am: &AM,
) -> (Arc<STree<AM>>, SpineItem<AM>, Arc<STree<AM>>) {
    match t.as_ref() {
        STree::Empty => panic!("s_split_levels on empty spine"),
        STree::Single { elem, .. } => (s_empty(), elem.clone(), s_empty()),
        STree::Deep { pr, mid, sf, .. } => {
            let pl = s_digit_meas(pr, am).0;
            if acc + pl > k {
                let mut cur = acc;
                for (i, x) in pr.iter().enumerate() {
                    if cur + x.levels() > k {
                        return (
                            s_from_digit(&pr[..i], am),
                            x.clone(),
                            s_deep_l(pr[i + 1..].to_vec(), Arc::clone(mid), sf.clone(), am),
                        );
                    }
                    cur += x.levels();
                }
            }
            let ml_tot = s_meas(mid, am).0;
            if acc + pl + ml_tot > k {
                let (ml, xs_item, mr) = s_split_levels_item(k, acc + pl, mid, am);
                let xs = xs_item.into_node();
                let mut cur = acc + pl + s_meas(&ml, am).0;
                for (i, x) in xs.items.iter().enumerate() {
                    if cur + x.levels() > k {
                        return (
                            s_deep_r(pr.clone(), ml, xs.items[..i].to_vec(), am),
                            x.clone(),
                            s_deep_l(xs.items[i + 1..].to_vec(), mr, sf.clone(), am),
                        );
                    }
                    cur += x.levels();
                }
            }
            let mut cur = acc + pl + ml_tot;
            for (i, x) in sf.iter().enumerate() {
                if cur + x.levels() > k {
                    return (
                        s_deep_r(pr.clone(), Arc::clone(mid), sf[..i].to_vec(), am),
                        x.clone(),
                        s_from_digit(&sf[i + 1..], am),
                    );
                }
                cur += x.levels();
            }
            unreachable!("s_split_levels k out of bounds")
        }
    }
}

fn s_split_levels<AM: ActedMonoid>(
    t: &Arc<STree<AM>>,
    k: usize,
    am: &AM,
) -> (Arc<STree<AM>>, Arc<STree<AM>>) {
    if matches!(t.as_ref(), STree::Empty) || k == 0 {
        return (s_empty(), Arc::clone(t));
    }
    if k >= s_meas(t, am).0 {
        return (Arc::clone(t), s_empty());
    }
    let (l, x, r) = s_split_levels_item(k, 0, t, am);
    (l, s_push_l_item(&r, x, am))
}

fn s_emit_item<AM: ActedMonoid>(item: &SpineItem<AM>, out: &mut Vec<Arc<ALevel<AM>>>) {
    match item {
        SpineItem::Level(l) => out.push(Arc::clone(l)),
        SpineItem::Node(n) => {
            for c in &n.items {
                s_emit_item(c, out);
            }
        }
    }
}

fn s_to_vec<AM: ActedMonoid>(t: &STree<AM>) -> Vec<Arc<ALevel<AM>>> {
    fn walk<AM: ActedMonoid>(nd: &STree<AM>, out: &mut Vec<Arc<ALevel<AM>>>) {
        match nd {
            STree::Empty => {}
            STree::Single { elem, .. } => s_emit_item(elem, out),
            STree::Deep { pr, mid, sf, .. } => {
                for x in pr {
                    s_emit_item(x, out);
                }
                walk(mid, out);
                for x in sf {
                    s_emit_item(x, out);
                }
            }
        }
    }
    let mut out = Vec::new();
    walk(t, &mut out);
    out
}

// ============================================================================
// Part 4: ActedFusionSpineDeque Nodes & Operations
// ============================================================================

#[derive(Clone)]
enum ANode<AM: ActedMonoid> {
    Leaf {
        dual: DualSummary<AM::Measure>,
        value: AM::Elem,
    },
    Branch {
        rank: usize,
        dual: DualSummary<AM::Measure>,
        children: Vec<Arc<ANode<AM>>>,
        router: FusionRangeNode<AM::Measure>,
        rev: bool,
        act: AM::Action,
    },
    Compound {
        rank: usize,
        dual: DualSummary<AM::Measure>,
        r_spine: Arc<STree<AM>>,
        l_spine: Arc<STree<AM>>,
        rev: bool,
        act: AM::Action,
    },
}

impl<AM: ActedMonoid> ANode<AM> {
    fn dual(&self) -> &DualSummary<AM::Measure> {
        match self {
            ANode::Leaf { dual, .. } => dual,
            ANode::Branch { dual, .. } => dual,
            ANode::Compound { dual, .. } => dual,
        }
    }
}

#[derive(Clone)]
struct ALevel<AM: ActedMonoid> {
    rank: usize,
    dual: DualSummary<AM::Measure>,
    digit: Vec<Arc<ANode<AM>>>,
    router: Option<FusionRangeNode<AM::Measure>>,
}

fn apply_node_tag<AM: ActedMonoid>(
    nd: &Arc<ANode<AM>>,
    rev: bool,
    act: &AM::Action,
    am: &AM,
) -> Arc<ANode<AM>> {
    if !rev && *act == am.a_id() {
        return Arc::clone(nd);
    }
    match nd.as_ref() {
        ANode::Leaf { value, .. } => {
            let nv = am.a_apply_elem(act, value);
            let du = am.dual_elem(&nv);
            Arc::new(ANode::Leaf { dual: du, value: nv })
        }
        ANode::Branch {
            rank,
            dual,
            children,
            router,
            rev: n_rev,
            act: n_act,
        } => {
            let (nr, na) = am.tag_compose(rev, act, *n_rev, n_act);
            let ndual = am.dual_apply_tag(rev, act, dual);
            Arc::new(ANode::Branch {
                rank: *rank,
                dual: ndual,
                children: children.clone(),
                router: router.clone(),
                rev: nr,
                act: na,
            })
        }
        ANode::Compound {
            rank,
            dual,
            r_spine,
            l_spine,
            rev: n_rev,
            act: n_act,
        } => {
            let (nr, na) = am.tag_compose(rev, act, *n_rev, n_act);
            let ndual = am.dual_apply_tag(rev, act, dual);
            Arc::new(ANode::Compound {
                rank: *rank,
                dual: ndual,
                r_spine: Arc::clone(r_spine),
                l_spine: Arc::clone(l_spine),
                rev: nr,
                act: na,
            })
        }
    }
}

fn make_alevel<AM: ActedMonoid>(
    rank: usize,
    digit: Vec<Arc<ANode<AM>>>,
    am: &AM,
) -> Arc<ALevel<AM>> {
    if rank == 0 {
        let mut acc = am.dual_id();
        for nd in &digit {
            acc = am.dual_combine(&acc, nd.dual());
        }
        Arc::new(ALevel {
            rank: 0,
            dual: acc,
            digit,
            router: None,
        })
    } else {
        let sums: Vec<DualSummary<AM::Measure>> =
            digit.iter().map(|nd| nd.dual().clone()).collect();
        let router = FusionRangeNode::build(&sums, am);
        let dual = router.total().clone();
        Arc::new(ALevel {
            rank,
            dual,
            digit,
            router: Some(router),
        })
    }
}

fn make_abranch<AM: ActedMonoid>(
    rank: usize,
    children: Vec<Arc<ANode<AM>>>,
    am: &AM,
) -> Arc<ANode<AM>> {
    let sums: Vec<DualSummary<AM::Measure>> =
        children.iter().map(|ch| ch.dual().clone()).collect();
    let router = FusionRangeNode::build(&sums, am);
    let dual = router.total().clone();
    Arc::new(ANode::Branch {
        rank,
        dual,
        children,
        router,
        rev: false,
        act: am.a_id(),
    })
}

fn make_acompound<AM: ActedMonoid>(
    rank: usize,
    r_spine: Arc<STree<AM>>,
    l_spine: Arc<STree<AM>>,
    am: &AM,
) -> Arc<ANode<AM>> {
    let (rl, rd) = s_meas(&r_spine, am);
    let (ll, ld) = s_meas(&l_spine, am);
    debug_assert_eq!(rl, rank);
    debug_assert_eq!(ll, rank);
    let dual = am.dual_combine(&rd, &ld);
    Arc::new(ANode::Compound {
        rank,
        dual,
        r_spine,
        l_spine,
        rev: false,
        act: am.a_id(),
    })
}

fn group_anodes<AM: ActedMonoid>(
    rank: usize,
    nodes: &[Arc<ANode<AM>>],
    b: usize,
    am: &AM,
) -> Vec<Arc<ANode<AM>>> {
    let half = b / 2;
    let n = nodes.len();
    let mut i = 0;
    let mut out = Vec::new();
    while n - i > b {
        if n - i < b + half {
            let mid = (n - i) / 2;
            out.push(make_abranch(rank, nodes[i..i + mid].to_vec(), am));
            out.push(make_abranch(rank, nodes[i + mid..].to_vec(), am));
            return out;
        }
        out.push(make_abranch(rank, nodes[i..i + b].to_vec(), am));
        i += b;
    }
    out.push(make_abranch(rank, nodes[i..].to_vec(), am));
    out
}

fn unpack_anode<AM: ActedMonoid>(nd: &ANode<AM>, am: &AM) -> Vec<Arc<ANode<AM>>> {
    match nd {
        ANode::Leaf { .. } => panic!("unpack_anode on leaf"),
        ANode::Branch {
            children,
            rev,
            act,
            ..
        } => {
            if *rev {
                children
                    .iter()
                    .rev()
                    .map(|c| apply_node_tag(c, *rev, act, am))
                    .collect()
            } else {
                children
                    .iter()
                    .map(|c| apply_node_tag(c, *rev, act, am))
                    .collect()
            }
        }
        ANode::Compound {
            rank,
            r_spine,
            l_spine,
            rev,
            act,
            ..
        } => {
            let (lvl_r, r_rest) = s_pop_l(r_spine, am);
            let (l_rest, lvl_l) = s_pop_r(l_spine, am);
            let mut raw = Vec::with_capacity(lvl_r.digit.len() + lvl_l.digit.len() + 1);
            raw.extend(lvl_r.digit.iter().cloned());
            if *rank > 1 {
                raw.push(make_acompound(rank - 1, r_rest, l_rest, am));
            }
            raw.extend(lvl_l.digit.iter().cloned());
            if *rev {
                raw.reverse();
            }
            raw.iter()
                .map(|c| apply_node_tag(c, *rev, act, am))
                .collect()
        }
    }
}

fn split_regrow_a<AM: ActedMonoid>(
    rank: usize,
    comb: &[Arc<ANode<AM>>],
    b: usize,
    am: &AM,
) -> (Arc<ALevel<AM>>, Vec<Arc<ANode<AM>>>, Arc<ALevel<AM>>) {
    let half = b / 2;
    let n = comb.len();
    let ld = make_alevel(rank, comb[..half].to_vec(), am);
    let mid = comb[half..n - half].to_vec();
    let rd = make_alevel(rank, comb[n - half..].to_vec(), am);
    (ld, mid, rd)
}

type PushHighResult<AM> = (Arc<STree<AM>>, Vec<Arc<ANode<AM>>>, Arc<STree<AM>>, usize);

fn af_push_l_high<AM: ActedMonoid>(
    l_high: &Arc<STree<AM>>,
    top: &[Arc<ANode<AM>>],
    r_spine: &Arc<STree<AM>>,
    h: usize,
    nd: Arc<ANode<AM>>,
    b: usize,
    am: &AM,
) -> PushHighResult<AM> {
    let max_d = 2 * b;
    if matches!(l_high.as_ref(), STree::Empty) {
        let mut comb = Vec::with_capacity(top.len() + 1);
        comb.push(nd);
        comb.extend(top.iter().cloned());
        if comb.len() <= max_d {
            return (s_empty(), comb, Arc::clone(r_spine), h);
        }
        let (ld, mid, rd) = split_regrow_a(h, &comb, b, am);
        return (
            s_push_l(&s_empty(), ld, am),
            group_anodes(h + 1, &mid, b, am),
            s_push_l(r_spine, rd, am),
            h + 1,
        );
    }
    let (lvl, l_rest) = s_pop_l(l_high, am);
    let mut comb = Vec::with_capacity(lvl.digit.len() + 1);
    comb.push(nd);
    comb.extend(lvl.digit.iter().cloned());
    if comb.len() <= max_d {
        return (
            s_push_l(&l_rest, make_alevel(lvl.rank, comb, am), am),
            top.to_vec(),
            Arc::clone(r_spine),
            h,
        );
    }
    let keep = make_alevel(lvl.rank, comb[..b + 1].to_vec(), am);
    let carry = make_abranch(lvl.rank + 1, comb[b + 1..].to_vec(), am);
    let (nl, nt, nr, nh) = af_push_l_high(&l_rest, top, r_spine, h, carry, b, am);
    (s_push_l(&nl, keep, am), nt, nr, nh)
}

fn af_push_r_high<AM: ActedMonoid>(
    l_spine: &Arc<STree<AM>>,
    top: &[Arc<ANode<AM>>],
    r_high: &Arc<STree<AM>>,
    h: usize,
    nd: Arc<ANode<AM>>,
    b: usize,
    am: &AM,
) -> PushHighResult<AM> {
    let max_d = 2 * b;
    if matches!(r_high.as_ref(), STree::Empty) {
        let mut comb = Vec::with_capacity(top.len() + 1);
        comb.extend(top.iter().cloned());
        comb.push(nd);
        if comb.len() <= max_d {
            return (Arc::clone(l_spine), comb, s_empty(), h);
        }
        let (ld, mid, rd) = split_regrow_a(h, &comb, b, am);
        return (
            s_push_r(l_spine, ld, am),
            group_anodes(h + 1, &mid, b, am),
            s_push_r(&s_empty(), rd, am),
            h + 1,
        );
    }
    let (r_rest, lvl) = s_pop_r(r_high, am);
    let mut comb = Vec::with_capacity(lvl.digit.len() + 1);
    comb.extend(lvl.digit.iter().cloned());
    comb.push(nd);
    if comb.len() <= max_d {
        return (
            Arc::clone(l_spine),
            top.to_vec(),
            s_push_r(&r_rest, make_alevel(lvl.rank, comb, am), am),
            h,
        );
    }
    let carry = make_abranch(lvl.rank + 1, comb[..b].to_vec(), am);
    let keep = make_alevel(lvl.rank, comb[b..].to_vec(), am);
    let (nl, nt, nr, nh) = af_push_r_high(l_spine, top, &r_rest, h, carry, b, am);
    (nl, nt, s_push_r(&nr, keep, am), nh)
}

type PopLHighResult<AM> = (
    Arc<ANode<AM>>,
    Arc<STree<AM>>,
    Vec<Arc<ANode<AM>>>,
    Arc<STree<AM>>,
    usize,
);

fn af_pop_l_high<AM: ActedMonoid>(
    l_high: &Arc<STree<AM>>,
    top: &[Arc<ANode<AM>>],
    r_spine: &Arc<STree<AM>>,
    h: usize,
    b: usize,
    am: &AM,
) -> PopLHighResult<AM> {
    let half = b / 2;
    let max_d = 2 * b;
    if matches!(l_high.as_ref(), STree::Empty) {
        let popped = Arc::clone(&top[0]);
        if top.len() > 1 {
            return (popped, s_empty(), top[1..].to_vec(), Arc::clone(r_spine), h);
        }
        if h == 0 {
            return (popped, s_empty(), Vec::new(), s_empty(), 0);
        }
        let (lvl_r, new_r) = s_pop_l(r_spine, am);
        return (popped, s_empty(), lvl_r.digit.clone(), new_r, h - 1);
    }
    let (lvl, l_rest) = s_pop_l(l_high, am);
    let head = Arc::clone(&lvl.digit[0]);
    if lvl.digit.len() > half {
        return (
            head,
            s_push_l(&l_rest, make_alevel(lvl.rank, lvl.digit[1..].to_vec(), am), am),
            top.to_vec(),
            Arc::clone(r_spine),
            h,
        );
    }
    let (borrowed, mut new_rest, mut new_top, mut new_r, mut new_h) =
        af_pop_l_high(&l_rest, top, r_spine, h, b, am);
    let mut unpacked = lvl.digit[1..].to_vec();
    unpacked.extend(unpack_anode(&borrowed, am));
    if new_h == lvl.rank {
        let mut comb = unpacked;
        comb.extend(new_top);
        if comb.len() <= max_d {
            return (head, s_empty(), comb, new_r, new_h);
        }
        let (ld, mid, rd) = split_regrow_a(lvl.rank, &comb, b, am);
        return (
            head,
            s_push_l(&s_empty(), ld, am),
            group_anodes(lvl.rank + 1, &mid, b, am),
            s_push_l(&new_r, rd, am),
            lvl.rank + 1,
        );
    }
    if unpacked.len() <= max_d {
        return (
            head,
            s_push_l(&new_rest, make_alevel(lvl.rank, unpacked, am), am),
            new_top,
            new_r,
            new_h,
        );
    }
    let keep = make_alevel(lvl.rank, unpacked[..b].to_vec(), am);
    for br in group_anodes(lvl.rank + 1, &unpacked[b..], b, am)
        .into_iter()
        .rev()
    {
        let res = af_push_l_high(&new_rest, &new_top, &new_r, new_h, br, b, am);
        new_rest = res.0;
        new_top = res.1;
        new_r = res.2;
        new_h = res.3;
    }
    (head, s_push_l(&new_rest, keep, am), new_top, new_r, new_h)
}

type PopRHighResult<AM> = (
    Arc<STree<AM>>,
    Vec<Arc<ANode<AM>>>,
    Arc<STree<AM>>,
    usize,
    Arc<ANode<AM>>,
);

fn af_pop_r_high<AM: ActedMonoid>(
    l_spine: &Arc<STree<AM>>,
    top: &[Arc<ANode<AM>>],
    r_high: &Arc<STree<AM>>,
    h: usize,
    b: usize,
    am: &AM,
) -> PopRHighResult<AM> {
    let half = b / 2;
    let max_d = 2 * b;
    if matches!(r_high.as_ref(), STree::Empty) {
        let popped = Arc::clone(&top[top.len() - 1]);
        if top.len() > 1 {
            return (
                Arc::clone(l_spine),
                top[..top.len() - 1].to_vec(),
                s_empty(),
                h,
                popped,
            );
        }
        if h == 0 {
            return (s_empty(), Vec::new(), s_empty(), 0, popped);
        }
        let (new_l, lvl_l) = s_pop_r(l_spine, am);
        return (new_l, lvl_l.digit.clone(), s_empty(), h - 1, popped);
    }
    let (r_rest, lvl) = s_pop_r(r_high, am);
    let tail = Arc::clone(&lvl.digit[lvl.digit.len() - 1]);
    let init_d = &lvl.digit[..lvl.digit.len() - 1];
    if lvl.digit.len() > half {
        return (
            Arc::clone(l_spine),
            top.to_vec(),
            s_push_r(&r_rest, make_alevel(lvl.rank, init_d.to_vec(), am), am),
            h,
            tail,
        );
    }
    let (mut new_l, mut new_top, mut new_rest, mut new_h, borrowed) =
        af_pop_r_high(l_spine, top, &r_rest, h, b, am);
    let mut unpacked = unpack_anode(&borrowed, am);
    unpacked.extend(init_d.iter().cloned());
    if new_h == lvl.rank {
        let mut comb = new_top;
        comb.extend(unpacked);
        if comb.len() <= max_d {
            return (new_l, comb, s_empty(), new_h, tail);
        }
        let (ld, mid, rd) = split_regrow_a(lvl.rank, &comb, b, am);
        return (
            s_push_r(&new_l, ld, am),
            group_anodes(lvl.rank + 1, &mid, b, am),
            s_push_r(&s_empty(), rd, am),
            lvl.rank + 1,
            tail,
        );
    }
    if unpacked.len() <= max_d {
        return (
            new_l,
            new_top,
            s_push_r(&new_rest, make_alevel(lvl.rank, unpacked, am), am),
            new_h,
            tail,
        );
    }
    let split_idx = unpacked.len() - b;
    let keep = make_alevel(lvl.rank, unpacked[split_idx..].to_vec(), am);
    for br in group_anodes(lvl.rank + 1, &unpacked[..split_idx], b, am) {
        let res = af_push_r_high(&new_l, &new_top, &new_rest, new_h, br, b, am);
        new_l = res.0;
        new_top = res.1;
        new_rest = res.2;
        new_h = res.3;
    }
    (new_l, new_top, s_push_r(&new_rest, keep, am), new_h, tail)
}

// ---- O(log n / log log n) Reversal- & Action-Aware Index & Range Query -----

fn index_anode<AM: ActedMonoid>(
    mut idx: usize,
    mut nd: Arc<ANode<AM>>,
    mut cur_rev: bool,
    mut cur_act: AM::Action,
    am: &AM,
) -> AM::Elem {
    loop {
        match nd.as_ref() {
            ANode::Leaf { value, .. } => return am.a_apply_elem(&cur_act, value),
            ANode::Branch {
                dual,
                children,
                router,
                rev,
                act,
                ..
            } => {
                let (nr, na) = am.tag_compose(cur_rev, &cur_act, *rev, act);
                cur_rev = nr;
                cur_act = na;
                if cur_rev {
                    idx = (dual.size - 1) - idx;
                }
                let (j, rem) = router.route(idx);
                let child = Arc::clone(&children[j]);
                idx = if cur_rev {
                    (child.dual().size - 1) - rem
                } else {
                    rem
                };
                nd = child;
            }
            ANode::Compound {
                dual,
                r_spine,
                l_spine,
                rev,
                act,
                ..
            } => {
                let (nr, na) = am.tag_compose(cur_rev, &cur_act, *rev, act);
                cur_rev = nr;
                cur_act = na;
                if cur_rev {
                    idx = (dual.size - 1) - idx;
                }
                let r_sz = s_meas(r_spine, am).1.size;
                let (lvl, rem0) = if idx < r_sz {
                    let (lp, lvl, _) = s_split_size(idx, r_spine, am);
                    (lvl, idx - s_meas(&lp, am).1.size)
                } else {
                    let q = idx - r_sz;
                    let (lp, lvl, _) = s_split_size(q, l_spine, am);
                    (lvl, q - s_meas(&lp, am).1.size)
                };
                match &lvl.router {
                    None => match lvl.digit[rem0].as_ref() {
                        ANode::Leaf { value, .. } => return am.a_apply_elem(&cur_act, value),
                        _ => unreachable!("expected leaf at rank 0"),
                    },
                    Some(rt) => {
                        let (j, rem1) = rt.route(rem0);
                        let child = Arc::clone(&lvl.digit[j]);
                        idx = if cur_rev {
                            (child.dual().size - 1) - rem1
                        } else {
                            rem1
                        };
                        nd = child;
                    }
                }
            }
        }
    }
}

fn query_level_range<AM: ActedMonoid>(
    lvl: &ALevel<AM>,
    lo: usize,
    hi: usize,
    am: &AM,
) -> DualSummary<AM::Measure> {
    if lo >= hi {
        return am.dual_id();
    }
    if lo == 0 && hi == lvl.dual.size {
        return lvl.dual.clone();
    }
    match &lvl.router {
        None => {
            let mut acc = am.dual_id();
            for nd in &lvl.digit[lo..hi] {
                acc = am.dual_combine(&acc, nd.dual());
            }
            acc
        }
        Some(rt) => {
            let (j_l, off_l) = rt.route(lo);
            let (j_r, off_r) = rt.route(hi - 1);
            if j_l == j_r {
                return query_anode_range(&lvl.digit[j_l], off_l, off_r + 1, am);
            }
            let left_p = query_anode_range(&lvl.digit[j_l], off_l, lvl.digit[j_l].dual().size, am);
            let mid_p = rt.range_summary(j_l + 1, j_r, am);
            let right_p = query_anode_range(&lvl.digit[j_r], 0, off_r + 1, am);
            let lm = am.dual_combine(&left_p, &mid_p);
            am.dual_combine(&lm, &right_p)
        }
    }
}

fn query_spine_range<AM: ActedMonoid>(
    spine: &Arc<STree<AM>>,
    lo: usize,
    hi: usize,
    am: &AM,
) -> DualSummary<AM::Measure> {
    if lo >= hi || matches!(spine.as_ref(), STree::Empty) {
        return am.dual_id();
    }
    let tot = s_meas(spine, am).1;
    if lo == 0 && hi == tot.size {
        return tot;
    }
    let (lp, lvl_l, r_after) = s_split_size(lo, spine, am);
    let l_off = lo - s_meas(&lp, am).1.size;
    let span = hi - lo;
    if l_off + span <= lvl_l.dual.size {
        return query_level_range(&lvl_l, l_off, l_off + span, am);
    }
    let left_p = query_level_range(&lvl_l, l_off, lvl_l.dual.size, am);
    let rem_hi = span - (lvl_l.dual.size - l_off);
    let (mid_sp, lvl_r, _) = s_split_size(rem_hi - 1, &r_after, am);
    let mid_p = s_meas(&mid_sp, am).1;
    let r_end = rem_hi - mid_p.size;
    let right_p = query_level_range(&lvl_r, 0, r_end, am);
    let lm = am.dual_combine(&left_p, &mid_p);
    am.dual_combine(&lm, &right_p)
}

fn query_anode_range<AM: ActedMonoid>(
    nd: &ANode<AM>,
    lo: usize,
    hi: usize,
    am: &AM,
) -> DualSummary<AM::Measure> {
    if lo >= hi {
        return am.dual_id();
    }
    let sz = nd.dual().size;
    if lo == 0 && hi == sz {
        return nd.dual().clone();
    }
    match nd {
        ANode::Leaf { dual, .. } => dual.clone(),
        ANode::Branch {
            children,
            router,
            rev,
            act,
            ..
        } => {
            let (p_lo, p_hi) = if *rev { (sz - hi, sz - lo) } else { (lo, hi) };
            let (j_l, off_l) = router.route(p_lo);
            let (j_r, off_r) = router.route(p_hi - 1);
            let phys = if j_l == j_r {
                query_anode_range(&children[j_l], off_l, off_r + 1, am)
            } else {
                let left_p = query_anode_range(&children[j_l], off_l, children[j_l].dual().size, am);
                let mid_p = router.range_summary(j_l + 1, j_r, am);
                let right_p = query_anode_range(&children[j_r], 0, off_r + 1, am);
                let lm = am.dual_combine(&left_p, &mid_p);
                am.dual_combine(&lm, &right_p)
            };
            am.dual_apply_tag(*rev, act, &phys)
        }
        ANode::Compound {
            r_spine,
            l_spine,
            rev,
            act,
            ..
        } => {
            let (p_lo, p_hi) = if *rev { (sz - hi, sz - lo) } else { (lo, hi) };
            let r_sz = s_meas(r_spine, am).1.size;
            let phys = if p_hi <= r_sz {
                query_spine_range(r_spine, p_lo, p_hi, am)
            } else if p_lo >= r_sz {
                query_spine_range(l_spine, p_lo - r_sz, p_hi - r_sz, am)
            } else {
                let p1 = query_spine_range(r_spine, p_lo, r_sz, am);
                let p2 = query_spine_range(l_spine, 0, p_hi - r_sz, am);
                am.dual_combine(&p1, &p2)
            };
            am.dual_apply_tag(*rev, act, &phys)
        }
    }
}

// ============================================================================
// Part 5: Public API: ActedFusionSpineDeque
// ============================================================================

/// Unified fully persistent catenable deque combining APFT, CDFR,
/// SpineFingerTree, and FusionSpineDeque.
#[derive(Clone)]
pub struct ActedFusionSpineDeque<AM: ActedMonoid> {
    l: Arc<STree<AM>>,
    top: Vec<Arc<ANode<AM>>>,
    top_router: Option<FusionRangeNode<AM::Measure>>,
    r: Arc<STree<AM>>,
    h: usize,
    b: usize,
    am: AM,
    dual: DualSummary<AM::Measure>,
    rev: bool,
    act: AM::Action,
}

impl<AM: ActedMonoid> ActedFusionSpineDeque<AM> {
    #[allow(clippy::too_many_arguments)]
    fn build(
        l: Arc<STree<AM>>,
        top: Vec<Arc<ANode<AM>>>,
        r: Arc<STree<AM>>,
        h: usize,
        b: usize,
        am: AM,
        rev: bool,
        act: AM::Action,
    ) -> Self {
        let (top_router, t_dual) = if top.is_empty() || h == 0 {
            let mut td = am.dual_id();
            for nd in &top {
                td = am.dual_combine(&td, nd.dual());
            }
            (None, td)
        } else {
            let sums: Vec<DualSummary<AM::Measure>> =
                top.iter().map(|nd| nd.dual().clone()).collect();
            let rt = FusionRangeNode::build(&sums, &am);
            let td = rt.total().clone();
            (Some(rt), td)
        };
        let lt = am.dual_combine(&s_meas(&l, &am).1, &t_dual);
        let base_dual = am.dual_combine(&lt, &s_meas(&r, &am).1);
        let dual = am.dual_apply_tag(rev, &act, &base_dual);
        ActedFusionSpineDeque {
            l,
            top,
            top_router,
            r,
            h,
            b,
            am,
            dual,
            rev,
            act,
        }
    }

    /// Create an empty deque with branching factor `b` (clamped to `[4, 11]`
    /// so every degree-`<= 2*b` FusionRouter fits in 512 bits).
    pub fn empty(am: AM, b: usize) -> Self {
        let clamped_b = b.clamp(4, 11);
        let a_id = am.a_id();
        Self::build(s_empty(), Vec::new(), s_empty(), 0, clamped_b, am, false, a_id)
    }

    /// Build a deque from an iterator of elements.
    pub fn from_iter<I: IntoIterator<Item = AM::Elem>>(am: AM, b: usize, iter: I) -> Self {
        let mut d = Self::empty(am, b);
        for x in iter {
            d = d.push_right(x);
        }
        d
    }

    #[inline]
    pub fn len(&self) -> usize {
        self.dual.size
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.dual.size == 0
    }

    #[inline]
    pub fn height(&self) -> usize {
        self.h
    }

    /// Return the monoidal summary of the entire sequence in O(1) worst-case time.
    #[inline]
    pub fn measure_all(&self) -> &AM::Measure {
        &self.dual.fwd
    }

    /// Return the full dualized summary `(size, fwd, rev)` in O(1) worst-case time.
    #[inline]
    pub fn dual_summary(&self) -> &DualSummary<AM::Measure> {
        &self.dual
    }

    /// Reverse the entire sequence in O(1) worst-case time (persistent).
    pub fn reverse(&self) -> Self {
        Self::build(
            Arc::clone(&self.l),
            self.top.clone(),
            Arc::clone(&self.r),
            self.h,
            self.b,
            self.am.clone(),
            !self.rev,
            self.act.clone(),
        )
    }

    /// Apply monoid action `act` globally in O(1) worst-case time (persistent).
    pub fn apply_all(&self, act: AM::Action) -> Self {
        let (nr, na) = self.am.tag_compose(false, &act, self.rev, &self.act);
        Self::build(
            Arc::clone(&self.l),
            self.top.clone(),
            Arc::clone(&self.r),
            self.h,
            self.b,
            self.am.clone(),
            nr,
            na,
        )
    }

    /// O(1) equality check by forward summary (exact w.h.p. under CDFR fingerprint monoid).
    pub fn equals_by_summary(&self, other: &Self) -> bool {
        self.dual.size == other.dual.size && self.dual.fwd == other.dual.fwd
    }

    #[inline]
    fn top_size(&self) -> usize {
        if self.h == 0 {
            self.top.len()
        } else {
            self.top_router.as_ref().map_or(0, |rt| rt.total().size)
        }
    }

    /// Indexed access in O(log min(i, n - i) / log log n) worst-case time.
    pub fn get(&self, idx: usize) -> Option<AM::Elem> {
        if idx >= self.dual.size {
            return None;
        }
        let p_idx = if self.rev {
            (self.dual.size - 1) - idx
        } else {
            idx
        };
        let l_sz = s_meas(&self.l, &self.am).1.size;
        if p_idx < l_sz {
            let (lp, lvl, _) = s_split_size(p_idx, &self.l, &self.am);
            let rem = p_idx - s_meas(&lp, &self.am).1.size;
            return Some(self.index_in_level(&lvl, rem));
        }
        let rem = p_idx - l_sz;
        let t_sz = self.top_size();
        if rem < t_sz {
            return match &self.top_router {
                None => match self.top[rem].as_ref() {
                    ANode::Leaf { value, .. } => Some(self.am.a_apply_elem(&self.act, value)),
                    _ => unreachable!("expected leaf at height 0"),
                },
                Some(rt) => {
                    let (j, rem1) = rt.route(rem);
                    let child = Arc::clone(&self.top[j]);
                    let c_idx = if self.rev {
                        (child.dual().size - 1) - rem1
                    } else {
                        rem1
                    };
                    Some(index_anode(
                        c_idx,
                        child,
                        self.rev,
                        self.act.clone(),
                        &self.am,
                    ))
                }
            };
        }
        let r_idx = rem - t_sz;
        let (lp, lvl, _) = s_split_size(r_idx, &self.r, &self.am);
        let rem_r = r_idx - s_meas(&lp, &self.am).1.size;
        Some(self.index_in_level(&lvl, rem_r))
    }

    fn index_in_level(&self, lvl: &ALevel<AM>, rem: usize) -> AM::Elem {
        match &lvl.router {
            None => match lvl.digit[rem].as_ref() {
                ANode::Leaf { value, .. } => self.am.a_apply_elem(&self.act, value),
                _ => unreachable!("expected leaf at rank 0"),
            },
            Some(rt) => {
                let (j, rem1) = rt.route(rem);
                let child = Arc::clone(&lvl.digit[j]);
                let c_idx = if self.rev {
                    (child.dual().size - 1) - rem1
                } else {
                    rem1
                };
                index_anode(c_idx, child, self.rev, self.act.clone(), &self.am)
            }
        }
    }

    /// Dualized monoidal summary over half-open range `[lo, hi)` in
    /// O(log n / log log n) worst-case time.
    pub fn query_range_dual(&self, lo: usize, hi: usize) -> DualSummary<AM::Measure> {
        let hi = hi.min(self.dual.size);
        if lo >= hi {
            return self.am.dual_id();
        }
        if lo == 0 && hi == self.dual.size {
            return self.dual.clone();
        }
        let (p_lo, p_hi) = if self.rev {
            (self.dual.size - hi, self.dual.size - lo)
        } else {
            (lo, hi)
        };
        let l_sz = s_meas(&self.l, &self.am).1.size;
        let t_sz = self.top_size();
        let lt_sz = l_sz + t_sz;

        let mut acc = self.am.dual_id();
        if p_lo < l_sz {
            let part = query_spine_range(&self.l, p_lo, p_hi.min(l_sz), &self.am);
            acc = self.am.dual_combine(&acc, &part);
        }
        if p_lo < lt_sz && p_hi > l_sz {
            let t_lo = p_lo.saturating_sub(l_sz);
            let t_hi = (p_hi - l_sz).min(t_sz);
            let t_res = match &self.top_router {
                None => {
                    let mut td = self.am.dual_id();
                    for nd in &self.top[t_lo..t_hi] {
                        td = self.am.dual_combine(&td, nd.dual());
                    }
                    td
                }
                Some(rt) => {
                    let (j_l, off_l) = rt.route(t_lo);
                    let (j_r, off_r) = rt.route(t_hi - 1);
                    if j_l == j_r {
                        query_anode_range(&self.top[j_l], off_l, off_r + 1, &self.am)
                    } else {
                        let p1 = query_anode_range(
                            &self.top[j_l],
                            off_l,
                            self.top[j_l].dual().size,
                            &self.am,
                        );
                        let p2 = rt.range_summary(j_l + 1, j_r, &self.am);
                        let p3 = query_anode_range(&self.top[j_r], 0, off_r + 1, &self.am);
                        let p12 = self.am.dual_combine(&p1, &p2);
                        self.am.dual_combine(&p12, &p3)
                    }
                }
            };
            acc = self.am.dual_combine(&acc, &t_res);
        }
        if p_hi > lt_sz {
            let part = query_spine_range(&self.r, p_lo.saturating_sub(lt_sz), p_hi - lt_sz, &self.am);
            acc = self.am.dual_combine(&acc, &part);
        }
        self.am.dual_apply_tag(self.rev, &self.act, &acc)
    }

    /// Monoidal summary over half-open range `[lo, hi)` in O(log n / log log n) worst-case time.
    pub fn query_range(&self, lo: usize, hi: usize) -> AM::Measure {
        self.query_range_dual(lo, hi).fwd
    }

    /// Palindrome check over `[lo, hi)` in O(log n / log log n) worst-case time
    /// (exact w.h.p. under CDFR dual fingerprint monoid).
    pub fn is_palindrome(&self, lo: usize, hi: usize) -> bool {
        let d = self.query_range_dual(lo, hi);
        d.fwd == d.rev
    }

    /// Substring equality check in O(log n / log log n) worst-case time
    /// (exact w.h.p. under CDFR dual fingerprint monoid).
    pub fn substring_equals(
        &self,
        l1: usize,
        r1: usize,
        other: &Self,
        l2: usize,
        r2: usize,
    ) -> bool {
        if r1.saturating_sub(l1) != r2.saturating_sub(l2) {
            return false;
        }
        self.query_range(l1, r1) == other.query_range(l2, r2)
    }

    fn as_untagged_root(&self) -> Self {
        if !self.rev && self.act == self.am.a_id() {
            return self.clone();
        }
        if self.h == 0 {
            let new_top: Vec<Arc<ANode<AM>>> = if self.rev {
                self.top
                    .iter()
                    .rev()
                    .map(|e| apply_node_tag(e, false, &self.act, &self.am))
                    .collect()
            } else {
                self.top
                    .iter()
                    .map(|e| apply_node_tag(e, false, &self.act, &self.am))
                    .collect()
            };
            let a_id = self.am.a_id();
            return Self::build(
                s_empty(),
                new_top,
                s_empty(),
                0,
                self.b,
                self.am.clone(),
                false,
                a_id,
            );
        }
        Self::from_iter(self.am.clone(), self.b, self.to_vec())
    }

    /// Push to the left end in O(1) amortized time (persistent).
    pub fn push_left(&self, x: AM::Elem) -> Self {
        let leaf = Arc::new(ANode::Leaf {
            dual: self.am.dual_elem(&x),
            value: x,
        });
        if self.rev && self.act == self.am.a_id() {
            let (nl, nt, nr, nh) =
                af_push_r_high(&self.l, &self.top, &self.r, self.h, leaf, self.b, &self.am);
            let a_id = self.am.a_id();
            return Self::build(nl, nt, nr, nh, self.b, self.am.clone(), true, a_id);
        }
        let base = self.as_untagged_root();
        let (nl, nt, nr, nh) =
            af_push_l_high(&base.l, &base.top, &base.r, base.h, leaf, base.b, &base.am);
        let a_id = base.am.a_id();
        Self::build(nl, nt, nr, nh, base.b, base.am, false, a_id)
    }

    /// Push to the right end in O(1) amortized time (persistent).
    pub fn push_right(&self, x: AM::Elem) -> Self {
        let leaf = Arc::new(ANode::Leaf {
            dual: self.am.dual_elem(&x),
            value: x,
        });
        if self.rev && self.act == self.am.a_id() {
            let (nl, nt, nr, nh) =
                af_push_l_high(&self.l, &self.top, &self.r, self.h, leaf, self.b, &self.am);
            let a_id = self.am.a_id();
            return Self::build(nl, nt, nr, nh, self.b, self.am.clone(), true, a_id);
        }
        let base = self.as_untagged_root();
        let (nl, nt, nr, nh) =
            af_push_r_high(&base.l, &base.top, &base.r, base.h, leaf, base.b, &base.am);
        let a_id = base.am.a_id();
        Self::build(nl, nt, nr, nh, base.b, base.am, false, a_id)
    }

    /// Pop from the left end in O(1) amortized time (persistent).
    pub fn pop_left(&self) -> Option<(AM::Elem, Self)> {
        if self.is_empty() {
            return None;
        }
        if self.rev && self.act == self.am.a_id() {
            let (nl, nt, nr, nh, leaf) =
                af_pop_r_high(&self.l, &self.top, &self.r, self.h, self.b, &self.am);
            let val = match leaf.as_ref() {
                ANode::Leaf { value, .. } => value.clone(),
                _ => unreachable!("expected leaf"),
            };
            let a_id = self.am.a_id();
            return Some((val, Self::build(nl, nt, nr, nh, self.b, self.am.clone(), true, a_id)));
        }
        let base = self.as_untagged_root();
        let (leaf, nl, nt, nr, nh) =
            af_pop_l_high(&base.l, &base.top, &base.r, base.h, base.b, &base.am);
        let val = match leaf.as_ref() {
            ANode::Leaf { value, .. } => value.clone(),
            _ => unreachable!("expected leaf"),
        };
        let a_id = base.am.a_id();
        Some((val, Self::build(nl, nt, nr, nh, base.b, base.am, false, a_id)))
    }

    /// Pop from the right end in O(1) amortized time (persistent).
    pub fn pop_right(&self) -> Option<(Self, AM::Elem)> {
        if self.is_empty() {
            return None;
        }
        if self.rev && self.act == self.am.a_id() {
            let (leaf, nl, nt, nr, nh) =
                af_pop_l_high(&self.l, &self.top, &self.r, self.h, self.b, &self.am);
            let val = match leaf.as_ref() {
                ANode::Leaf { value, .. } => value.clone(),
                _ => unreachable!("expected leaf"),
            };
            let a_id = self.am.a_id();
            return Some((Self::build(nl, nt, nr, nh, self.b, self.am.clone(), true, a_id), val));
        }
        let base = self.as_untagged_root();
        let (nl, nt, nr, nh, leaf) =
            af_pop_r_high(&base.l, &base.top, &base.r, base.h, base.b, &base.am);
        let val = match leaf.as_ref() {
            ANode::Leaf { value, .. } => value.clone(),
            _ => unreachable!("expected leaf"),
        };
        let a_id = base.am.a_id();
        Some((Self::build(nl, nt, nr, nh, base.b, base.am, false, a_id), val))
    }

    /// Concatenate two deques in O(log^(1/5) n) amortized time (persistent).
    pub fn concat(left: &Self, right: &Self) -> Self {
        if left.is_empty() {
            return right.clone();
        }
        if right.is_empty() {
            return left.clone();
        }
        let l = left.as_untagged_root();
        let r = right.as_untagged_root();
        let am = l.am.clone();
        let b = l.b;
        let max_d = 2 * b;
        let h1 = l.h;
        let h2 = r.h;
        let a_id = am.a_id();

        if h1 == h2 {
            let mut comb = Vec::with_capacity(l.top.len() + r.top.len() + 1);
            comb.extend(l.top.iter().cloned());
            if h1 > 0 {
                comb.push(make_acompound(h1, Arc::clone(&l.r), Arc::clone(&r.l), &am));
            }
            comb.extend(r.top.iter().cloned());
            if comb.len() <= max_d {
                return Self::build(l.l, comb, r.r, h1, b, am, false, a_id);
            }
            let (ld, mid, rd) = split_regrow_a(h1, &comb, b, &am);
            return Self::build(
                s_push_r(&l.l, ld, &am),
                group_anodes(h1 + 1, &mid, b, &am),
                s_push_l(&r.r, rd, &am),
                h1 + 1,
                b,
                am,
                false,
                a_id,
            );
        }

        if h1 < h2 {
            let (l2_low, l2_high) = s_split_levels(&r.l, h1, &am);
            let mut push_list = Vec::with_capacity(l.top.len() + 1);
            push_list.extend(l.top.iter().cloned());
            if h1 > 0 {
                push_list.push(make_acompound(h1, Arc::clone(&l.r), l2_low, &am));
            }
            let (mut cur_lh, mut cur_top, mut cur_r, mut cur_h) = (l2_high, r.top, r.r, h2);
            for nd in push_list.into_iter().rev() {
                let res = af_push_l_high(&cur_lh, &cur_top, &cur_r, cur_h, nd, b, &am);
                cur_lh = res.0;
                cur_top = res.1;
                cur_r = res.2;
                cur_h = res.3;
            }
            let new_l = s_concat(&l.l, &cur_lh, &am);
            return Self::build(new_l, cur_top, cur_r, cur_h, b, am, false, a_id);
        }

        let (r1_high, r1_low) = s_split_levels(&l.r, h1 - h2, &am);
        let mut push_list = Vec::with_capacity(r.top.len() + 1);
        if h2 > 0 {
            push_list.push(make_acompound(h2, r1_low, Arc::clone(&r.l), &am));
        }
        push_list.extend(r.top.iter().cloned());
        let (mut cur_l, mut cur_top, mut cur_rh, mut cur_h) = (l.l, l.top, r1_high, h1);
        for nd in push_list {
            let res = af_push_r_high(&cur_l, &cur_top, &cur_rh, cur_h, nd, b, &am);
            cur_l = res.0;
            cur_top = res.1;
            cur_rh = res.2;
            cur_h = res.3;
        }
        let new_r = s_concat(&cur_rh, &r.r, &am);
        Self::build(cur_l, cur_top, new_r, cur_h, b, am, false, a_id)
    }

    /// Materialize the sequence into a `Vec` in O(n) time, applying all lazy
    /// reversals and actions.
    pub fn to_vec(&self) -> Vec<AM::Elem> {
        fn emit<AM: ActedMonoid>(
            nd: &ANode<AM>,
            rev: bool,
            act: &AM::Action,
            am: &AM,
            out: &mut Vec<AM::Elem>,
        ) {
            match nd {
                ANode::Leaf { value, .. } => out.push(am.a_apply_elem(act, value)),
                ANode::Branch {
                    children,
                    rev: n_rev,
                    act: n_act,
                    ..
                } => {
                    let (nr, na) = am.tag_compose(rev, act, *n_rev, n_act);
                    if nr {
                        for c in children.iter().rev() {
                            emit(c, nr, &na, am, out);
                        }
                    } else {
                        for c in children {
                            emit(c, nr, &na, am, out);
                        }
                    }
                }
                ANode::Compound {
                    r_spine,
                    l_spine,
                    rev: n_rev,
                    act: n_act,
                    ..
                } => {
                    let (nr, na) = am.tag_compose(rev, act, *n_rev, n_act);
                    if !nr {
                        for lvl in s_to_vec(r_spine) {
                            for c in &lvl.digit {
                                emit(c, false, &na, am, out);
                            }
                        }
                        for lvl in s_to_vec(l_spine) {
                            for c in &lvl.digit {
                                emit(c, false, &na, am, out);
                            }
                        }
                    } else {
                        for lvl in s_to_vec(l_spine).into_iter().rev() {
                            for c in lvl.digit.iter().rev() {
                                emit(c, true, &na, am, out);
                            }
                        }
                        for lvl in s_to_vec(r_spine).into_iter().rev() {
                            for c in lvl.digit.iter().rev() {
                                emit(c, true, &na, am, out);
                            }
                        }
                    }
                }
            }
        }

        let mut out = Vec::with_capacity(self.dual.size);
        if !self.rev {
            for lvl in s_to_vec(&self.l) {
                for nd in &lvl.digit {
                    emit(nd, false, &self.act, &self.am, &mut out);
                }
            }
            for nd in &self.top {
                emit(nd, false, &self.act, &self.am, &mut out);
            }
            for lvl in s_to_vec(&self.r) {
                for nd in &lvl.digit {
                    emit(nd, false, &self.act, &self.am, &mut out);
                }
            }
        } else {
            for lvl in s_to_vec(&self.r).into_iter().rev() {
                for nd in lvl.digit.iter().rev() {
                    emit(nd, true, &self.act, &self.am, &mut out);
                }
            }
            for nd in self.top.iter().rev() {
                emit(nd, true, &self.act, &self.am, &mut out);
            }
            for lvl in s_to_vec(&self.l).into_iter().rev() {
                for nd in lvl.digit.iter().rev() {
                    emit(nd, true, &self.act, &self.am, &mut out);
                }
            }
        }
        out
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    struct SplitMix64(u64);

    impl SplitMix64 {
        fn next_u64(&mut self) -> u64 {
            self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
            let mut z = self.0;
            z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
            z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
            z ^ (z >> 31)
        }

        fn gen_range_usize(&mut self, lo: usize, hi_inclusive: usize) -> usize {
            let span = (hi_inclusive - lo + 1) as u64;
            lo + (self.next_u64() % span) as usize
        }

        fn gen_range_i128(&mut self, lo: i128, hi_inclusive: i128) -> i128 {
            let span = (hi_inclusive - lo + 1) as u64;
            lo + (self.next_u64() % span) as i128
        }
    }

    #[test]
    fn test_affine_acted_fuzz() {
        let mut rng = SplitMix64(20_261_203);
        let mut pool: Vec<(ActedFusionSpineDeque<AffineSumMonoid>, Vec<i128>)> = (0..10)
            .map(|_| (ActedFusionSpineDeque::empty(AffineSumMonoid, 6), Vec::new()))
            .collect();
        let mut snapshots = Vec::new();

        for step in 0..1000usize {
            let op_w = rng.gen_range_usize(0, 99);
            let idx = rng.gen_range_usize(0, 9);
            let (mut t, mut r) = pool[idx].clone();

            if op_w < 22 {
                let v = rng.gen_range_i128(-20, 20);
                t = t.push_left(v);
                r.insert(0, v);
            } else if op_w < 44 {
                let v = rng.gen_range_i128(-20, 20);
                t = t.push_right(v);
                r.push(v);
            } else if op_w < 58 && !r.is_empty() {
                let (v, nt) = t.pop_left().expect("non-empty pop_left");
                assert_eq!(v, r[0], "step {step} pop_left mismatch");
                t = nt;
                r.remove(0);
            } else if op_w < 72 && !r.is_empty() {
                let (nt, v) = t.pop_right().expect("non-empty pop_right");
                assert_eq!(v, *r.last().unwrap(), "step {step} pop_right mismatch");
                t = nt;
                r.pop();
            } else if op_w < 82 {
                let idx2 = rng.gen_range_usize(0, 9);
                let (t2, r2) = &pool[idx2];
                if r.len() + r2.len() <= 400 {
                    t = ActedFusionSpineDeque::concat(&t, t2);
                    r.extend_from_slice(r2);
                }
            } else if op_w < 90 {
                t = t.reverse();
                r.reverse();
            } else if op_w < 96 {
                let a = rng.gen_range_i128(1, 3);
                let b = rng.gen_range_i128(-5, 5);
                t = t.apply_all((a, b));
                for x in &mut r {
                    *x = a * *x + b;
                }
            } else {
                let idx2 = rng.gen_range_usize(0, 9);
                pool[idx2] = (t.clone(), r.clone());
            }

            pool[idx] = (t.clone(), r.clone());
            let expected_sum: i128 = r.iter().sum();
            assert_eq!(t.len(), r.len());
            assert_eq!(*t.measure_all(), expected_sum);
            assert_eq!(t.to_vec(), r);

            if !r.is_empty() {
                let n = r.len();
                for ci in [0, n / 2, n - 1] {
                    assert_eq!(t.get(ci), Some(r[ci]));
                }
                for _ in 0..3 {
                    let p = rng.gen_range_usize(0, n);
                    let q = rng.gen_range_usize(0, n);
                    let (lo, hi) = if p <= q { (p, q) } else { (q, p) };
                    let sub_sum: i128 = r[lo..hi].iter().sum();
                    assert_eq!(t.query_range(lo, hi), sub_sum);
                }
            }

            if step % 100 == 0 {
                snapshots.push((t, r));
            }
        }

        for (st, sr) in snapshots {
            assert_eq!(st.to_vec(), sr);
            assert_eq!(*st.measure_all(), sr.iter().sum::<i128>());
        }
    }

    #[test]
    fn test_cdfr_fingerprint_ops() {
        let pal = [1u64, 2, 3, 4, 5, 4, 3, 2, 1];
        let mut seq = vec![9u64, 8, 7];
        seq.extend_from_slice(&pal);
        seq.extend_from_slice(&[6, 5, 4]);
        seq.extend_from_slice(&pal);
        seq.extend_from_slice(&[3, 2]);

        let t1 = ActedFusionSpineDeque::from_iter(CdfrFingerprintMonoid, 6, seq.iter().copied());
        let mut t2 = ActedFusionSpineDeque::empty(CdfrFingerprintMonoid, 6);
        for &x in seq.iter().rev() {
            t2 = t2.push_left(x);
        }

        assert!(t1.equals_by_summary(&t2));
        assert!(t1.is_palindrome(3, 12));
        assert!(t1.is_palindrome(15, 24));
        assert!(!t1.is_palindrome(0, 12));
        assert!(t1.substring_equals(3, 12, &t2, 15, 24));
        assert!(t1.reverse().equals_by_summary(&t2.reverse()));
        assert!(t1.reverse().is_palindrome(2, 11));

        let mut rng = SplitMix64(777);
        let arr: Vec<u64> = (0..200).map(|_| rng.gen_range_usize(0, 3) as u64).collect();
        let d = ActedFusionSpineDeque::from_iter(CdfrFingerprintMonoid, 8, arr.iter().copied());
        for _ in 0..200 {
            let p = rng.gen_range_usize(0, 200);
            let q = rng.gen_range_usize(0, 200);
            let (lo, hi) = if p <= q { (p, q) } else { (q, p) };
            let sub = &arr[lo..hi];
            let is_pal = sub.iter().eq(sub.iter().rev());
            assert_eq!(d.is_palindrome(lo, hi), is_pal);
        }
    }
}
