"""Recompute immutable source identities, import path and proposed replacement footprint."""
import argparse
from collections import deque
import hashlib
from pathlib import Path
import re

TARGET = "Lib/Shimura/Deformation/TangentCount.lean"
CONSUMER = "Lib/Shimura/Deformation/TangentBound.lean"
RANGES = [
    (29,57,"classification of linear monomial by counting fixed points"),
    (151,181,"dual functional and cofactor induction"),
    (209,210,"arbitrary tangent lift field"),
    (262,270,"arbitrary tangent lift construction"),
    (276,310,"coefficient recovery from an arbitrary lifted point"),
    (344,414,"lowest terms, scalar recovery and separation"),
    (452,455,"extraction of arbitrary dual coefficient functionals"),
    (482,499,"coupling connected coefficients to the etale data"),
]
SYMBOLS = [
    "mem_powers_card_of_isLinearMap_pow","exists_dual_mul_eq","eq_zero_of_dvd_cofactor",
    "pow_eq_div_of_isLocalParameter","eq_zero_of_isLocalParameter","finrank_le_of_placeTorsion",
]
def blob(p):
    data = p.read_bytes()
    return hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest()

def strip_comments(s):
    """Retain line breaks and source token boundaries. Handles nested Lean block comments."""
    out = []
    block = 0
    line = False
    string = False
    escape = False
    i = 0
    while i < len(s):
        c = s[i]
        pair = s[i:i+2]
        if line:
            if c == "\n":
                out.append(c)
                line = False
            else:
                out.append(" ")
        elif block:
            if pair == "/-":
                block += 1
                out.append("  ")
                i += 1
            elif pair == "-/":
                block -= 1
                out.append("  ")
                i += 1
            else:
                out.append(c if c == "\n" else " ")
        elif string:
            out.append(c)
            if escape:
                escape = False
            elif c == "\\":
                escape = True
            elif c == '"':
                string = False
        elif pair in ("/-","--"):
            line = pair == "--"
            block = int(pair == "/-")
            out.append("  ")
            i += 1
        else:
            string = c == '"'
            out.append(c)
        i += 1
    return "".join(out)

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("src",type=Path,help="Path to the grh/src directory")
    args = parser.parse_args()
    root = args.src
    paths = sorted(root.rglob("*.lean"))
    source = (root/TARGET).read_text(encoding="utf8")
    lines = strip_comments(source).splitlines()
    print("target path, physical lines, Git blob:",TARGET,len(lines),blob(root/TARGET))
    print("consumer path, physical lines, Git blob:",CONSUMER,
          len((root/CONSUMER).read_text().splitlines()),blob(root/CONSUMER))
    print("physical / nonblank noncomment lines in disjoint review ranges:")
    assert all(b < c for (_,b,_),(c,_,_) in zip(RANGES,RANGES[1:]))
    total = code_total = 0
    for a,b,label in RANGES:
        amount = b-a+1
        code = sum(bool(s.strip()) for s in lines[a-1:b])
        print(f"{a:3}-{b:<3}  {amount:2}/{code:2}  {label}")
        total += amount
        code_total += code
    print(f"total: {total}/{code_total} (gross, before replacements)")
    imports = {}
    references = {key:[] for key in SYMBOLS}
    for path in paths:
        name = path.relative_to(root).as_posix()
        code = strip_comments(path.read_text(encoding="utf8"))
        imports[name] = [x.replace(".","/")+".lean" for x in
                         re.findall(r"(?m)^import\s+([\w.]+)",code)]
        if name != TARGET:
            for key in SYMBOLS:
                if key in code:
                    references[key].extend(f"{name}:{idx}" for idx,line in enumerate(
                        code.splitlines(),1) if re.search(r"\b"+key+r"\b",line))
    print(f"external identifier uses in {len(paths)} source modules (comments stripped):")
    for key, locations in references.items():
        print(key, ", ".join(locations) if locations else "none")
    queue = deque([["Main.lean"]])
    seen = set()
    while queue:
        route = queue.popleft()
        current = route[-1]
        if current == TARGET:
            print("one shortest static import route to the target:\n"+"\n".join(route))
            break
        if current not in seen:
            seen.add(current)
            queue.extend(route+[p] for p in imports.get(current,[]) if p in imports)
    else:
        raise ValueError("No import route found")
if __name__ == "__main__":
    main()
