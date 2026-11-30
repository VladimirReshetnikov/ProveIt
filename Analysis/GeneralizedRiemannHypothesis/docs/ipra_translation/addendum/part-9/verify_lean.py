"""Rebuild this addendum's Lean modules in a fresh directory at the pinned ProveIt revision."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import runpy
import subprocess
import tempfile

PIN = "2d326cea3c0e8a023c41e25b119ba6a80709e55d"
KIT = Path("Analysis/GeneralizedRiemannHypothesis/docs/ipra_translation")
TRUST = {"propext", "Classical.choice", "Quot.sound"}
IMPORT = re.compile(r"^import ([A-Za-z][\w.]*)\s*$", re.M)
EXPECTED = {"BesselBeta","ExactWindow","MonicSupport","ResidualDivisor","CertifiedTransfer","SieveAssembly","ProductMonotone"}


def run(cwd, args, env=None):
    proc = subprocess.run(args, cwd=cwd, env=env, text=True, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT)
    if proc.returncode:
        raise RuntimeError(f"{' '.join(map(str,args))}\n{proc.stdout}")
    return proc.stdout.strip()


def blob(data):
    return hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest()


def compile_bundle(root, bundle, lake):
    if run(root, ["git","rev-parse","HEAD"]) != PIN:
        raise ValueError("Check out commit "+PIN)
    run(root, ["git","diff","--exit-code","HEAD","--","Logic/PrimitiveRecursiveArithmetic",
               str(KIT),"lakefile.toml","lake-manifest.json","lean-toolchain"])
    print("ProveIt", PIN, flush=True)
    declared = json.loads((root/"lake-manifest.json").read_text())["packages"]
    # Lake fetches missing dependencies on an initialized checkout without changing the pin.
    version = run(root,[lake,"env","lean","--version"])
    if "version 4.32.0," not in version:
        raise ValueError(version)
    print(version, flush=True)
    for package in declared:
        dep = root/".lake/packages"/package["name"]
        if run(dep,["git","rev-parse","HEAD"]) != package["rev"]:
            raise ValueError("Wrong dependency revision: "+package["name"])
        run(dep, ["git","diff","--exit-code","HEAD","--","*.lean","lakefile.toml","lakefile.lean"])
        print(f"dependency {package['name']} {package['rev']}", flush=True)
    kit=root/KIT
    adapter=runpy.run_path(str(kit/"artifacts/part-5/integration/packet_replay.py"))
    sources={}
    for rel in json.loads((kit/"addendum/part-7/cert/sources.json").read_text())["git_blobs"]:
        if rel.endswith(".lean") and ("/artifacts/part-5/" in rel or "/addendum/part-7/arithmetic/" in rel):
            path=root/rel.replace("/addendum/part-7/arithmetic/","/artifacts/part-7/arithmetic/")
            sources[path.stem]=path
    sources["RealReceiver"]=root/adapter["PINS"]["adapter"]
    sources["LogFloor"]=kit/"artifacts/part-6/bit_art/upstream/LogFloor.lean"
    sources["MonicProduct"]=kit/"addendum/part-7/cert/MonicProduct.lean"
    for sub in ("kernel","endpoint","analytic"):
        for path in (kit/"addendum/part-8"/sub).glob("*.lean"):
            sources[path.stem]=path
    additions={}
    for sub in ("arithmetic","period"):
        for path in sorted((bundle/sub).glob("*.lean")):
            if path.stem in additions or path.stem in sources:
                raise ValueError("Conflicting module name: "+path.stem)
            additions[path.stem]=path
    if not EXPECTED <= additions.keys():
        raise ValueError(f"Missing deliverable modules: {EXPECTED-additions.keys()}")
    sources.update(additions)
    ordered=[]
    project=set()
    codes={}
    visiting=set()

    def visit(name):
        if name in codes:
            return
        if name in visiting:
            raise ValueError("Import cycle: "+name)
        visiting.add(name)
        path=sources[name]
        data=path.read_bytes()
        code=data.decode()
        if name not in additions:
            rel=path.relative_to(root).as_posix()
            expected=run(root,["git","rev-parse",f"{PIN}:{rel}"])
            if blob(data)!=expected:
                raise ValueError(f"Blob mismatch for {rel}")
            code=adapter["in_project"](name,code)
        for dep in IMPORT.findall(code):
            if dep in sources:
                visit(dep)
            elif dep.startswith(("IPRADerivations.","ConciseIPRA.")):
                project.add(dep)
            elif dep not in ("Std","Lean","Mathlib"):
                raise ValueError("Unknown supplemental import: "+dep)
        visiting.remove(name)
        codes[name]=code
        ordered.append(name)
    for name in sorted(additions):
        visit(name)
    build=run(root,[lake,"build",*[t+":olean" for t in sorted(project)]])
    print(build.splitlines()[-1],flush=True)
    lean=Path(run(root,[lake,"env","lean","--print-prefix"]))/"bin/lean"
    paths=run(root,[lake,"env","printenv","LEAN_PATH"]).split(os.pathsep)
    audited=0
    with tempfile.TemporaryDirectory(prefix="ipra-grh-X-") as tmp:
        work=Path(tmp)
        env=dict(os.environ,LEAN_PATH=os.pathsep.join([str(work)]+[str((root/x).resolve()) for x in paths if x]))
        for name in ordered:
            code=codes[name]
            (work/(name+".lean")).write_text(code)
            result=run(work,[str(lean),"-s","65536","-o",name+".olean",name+".lean"],env)
            if "sorryAx" in result or "declaration uses 'sorry'" in result:
                raise ValueError(result)
            if name not in additions:
                print(f"import {name} {blob(sources[name].read_bytes())}",flush=True)
                continue
            if re.search(r"^\s*(?:axiom|sorry|admit)\b",code,re.M):
                raise ValueError("Unproved declaration or tactic in "+name)
            wanted=set(re.findall(r"^#print axioms ([\w.]+)\s*$",code,re.M))
            got=set()
            for ident,axioms in re.findall(r"'([\w.]+)' depends on axioms: \[([^\]]*)\]",result):
                if set(filter(None,axioms.split(", ")))-TRUST:
                    raise ValueError(result)
                got.add(ident.rsplit(".",1)[-1])
            for ident in re.findall(r"'([\w.]+)' does not depend on any axioms",result):
                got.add(ident.rsplit(".",1)[-1])
            if not wanted or got!={s.rsplit(".",1)[-1] for s in wanted}:
                raise ValueError(f"Incomplete axiom inventory for {name}: {result}")
            print(f"module {name} sha256 {hashlib.sha256(code.encode()).hexdigest()}\n{result}",flush=True)
            audited+=len(got)
    print(f"PASS: {len(additions)} new modules, {audited} advertised declarations, "
          f"{len(ordered)-len(additions)} supplemental imports compiled from source.",flush=True)


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("repo",type=Path,help="clean ProveIt checkout at "+PIN)
    parser.add_argument("--lake",default="lake",help="Lake for Lean 4.32.0")
    parser.add_argument("--bundle",type=Path,default=Path(__file__).resolve().parent,
                        help="directory containing arithmetic/ and period/ (default: script directory)")
    args=parser.parse_args()
    compile_bundle(args.repo.resolve(),args.bundle.resolve(),args.lake)
