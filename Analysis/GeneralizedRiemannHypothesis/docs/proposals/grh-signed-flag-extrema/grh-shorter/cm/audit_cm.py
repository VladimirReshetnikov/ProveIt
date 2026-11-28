"""Source and proposal-neighbor checks at the two stated Git revisions."""
import argparse
import collections
import pathlib
import re
import subprocess

parser=argparse.ArgumentParser()
parser.add_argument("repository", type=pathlib.Path)
args=parser.parse_args()
here=pathlib.Path(__file__).resolve().parent
pin="82d756a44de7a44a0a1a14ce974856bad9a1a835"
new="033bb93ec8e3b2fb979769457286b5c5c5faded1"
src="Analysis/GeneralizedRiemannHypothesis/Lean/grh/src"
target="Lib/CM/FiniteLattices.lean"

def git(*args_):
    return subprocess.check_output(["git","-C",str(args.repository),*args_],text=True).rstrip("\n")

def visible(source):
    lines=[]; nesting=0
    for line in source.splitlines():
        parts=[]; pos=0
        while pos < len(line):
            pair=line[pos:pos+2]
            if pair == "/-":
                nesting+=1; pos+=2
            elif nesting and pair == "-/":
                nesting-=1; pos+=2
            elif not nesting and pair == "--":
                break
            else:
                if not nesting: parts.append(line[pos])
                pos+=1
        lines.append("".join(parts))
    return lines

old=git("show",f"{pin}:{src}/{target}")
newfile=(here/"FiniteLattices.lean").read_text()
print("Main reference:",pin)
print("Upstream file:",target)
for sha in [pin,new]:
    print("Blob",sha,git("rev-parse",f"{sha}:{src}/{target}"))
for tag, data in [("upstream",old),("candidate, application uncompiled",newfile)]:
    print(tag,"physical lines",len(data.splitlines()),
          "nonblank noncomment lines",sum(bool(l.strip()) for l in visible(data)))
decls=re.findall(r'^lemma ([\w.]+)',"\n".join(visible(old)),flags=re.M)
hits=collections.defaultdict(list)
# Read the detached working tree only if it matches the pinned source tree.
assert git("rev-parse",f"HEAD:{src}")==git("rev-parse",f"{pin}:{src}")
root=args.repository/src
for f in root.rglob("*.lean"):
    rel=f.relative_to(root).as_posix()
    if rel==target: continue
    for no,line in enumerate(visible(f.read_text()),1):
        for d in decls:
            if re.search(r'(?<!\w)'+re.escape(d.split('.')[-1])+r'(?!\w)',line):
                hits[d].append(f"{rel}:{no}")
print("External references to full source declaration names or their final component")
for name in decls: print(name,",".join(hits[name]) or "none",sep="\t")
