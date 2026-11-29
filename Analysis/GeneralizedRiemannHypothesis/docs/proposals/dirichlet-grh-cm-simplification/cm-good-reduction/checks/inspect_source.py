"""Verify the revision, patch, size, public endpoint and in-tree references."""
from pathlib import Path
import argparse
import re
import subprocess

PIN = "cb598e155abe988e665222b7865f30f2c10bebef"
PROJECT = Path("Analysis/GeneralizedRiemannHypothesis/Lean/grh")
MODULE = PROJECT / "src/Lib/CM/GoodReduction.lean"
BLOB = "6f968a327771f8ad6cb73bd43c393a6112140dc4"
HERE = Path(__file__).resolve().parents[1]

def code_lines(source):
    """Remove nested Lean comments and blanks; count lines with remaining text."""
    result, depth, quoted = [], 0, False
    for line in source.splitlines():
        i, code = 0, ""
        while i < len(line):
            pair = line[i:i+2]
            if depth:
                if pair == "/-":
                    depth += 1
                    i += 2
                elif pair == "-/":
                    depth -= 1
                    i += 2
                else:
                    i += 1
            elif quoted:
                code += line[i]
                if line[i] == "\\" and i + 1 < len(line):
                    code += line[i+1]
                    i += 2
                else:
                    if line[i] == '"':
                        quoted = False
                    i += 1
            elif pair == "--":
                break
            elif pair == "/-":
                depth += 1
                i += 2
            else:
                code += line[i]
                if line[i] == '"':
                    quoted = True
                i += 1
        result.append(code)
    assert depth == 0
    return result

def git(checkout, *args):
    return subprocess.check_output(["git", "-C", checkout, *args], text=True).strip()

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("checkout", type=Path)
    checkout = parser.parse_args().checkout.resolve()
    assert git(checkout, "rev-parse", "HEAD") in {PIN, "5de4aafaf8fc5d50e4050a970dee52284c41c8ba"}, "use one of the two report revisions"
    assert git(checkout, "hash-object", MODULE) == BLOB, "source differs from the baseline"
    git(checkout, "apply", "--check", HERE / "lean/good-reduction.patch")
    original = (checkout / MODULE).read_text()
    replacement = (HERE / "lean/GoodReduction.lean").read_text()
    def signature(s):
        return s.split("\nlemma norm_disc_eq_one", 1)[1].split(" := by", 1)[0]
    assert signature(original) == signature(replacement)
    for label, s in [("original", original), ("candidate", replacement)]:
        whole = code_lines(s)
        first = s.splitlines().index("section GoodReduction")
        print(label, "physical", len(whole), "code", sum(bool(x.strip()) for x in whole),
              "from section GoodReduction onward", len(whole)-first, "physical",
              sum(bool(x.strip()) for x in whole[first:]), "code")
    decl = re.compile(r"^(?:noncomputable )?(?:lemma|theorem|def|structure) ([\w₀-₉.']+)", re.M)
    removed = set(decl.findall(original)) - set(decl.findall(replacement))
    print("Removed named declarations:", ", ".join(sorted(removed)))
    hits = []
    removed_names = sorted(d.rsplit(".", 1)[-1] for d in removed)
    old = re.compile(r"(?<![\w'])(" + "|".join(map(re.escape, removed_names)) + r")(?![\w'])")
    old_hits = []
    for file in sorted((checkout / PROJECT / "src").rglob("*.lean")):
        if file == checkout / MODULE:
            continue
        for number, line in enumerate(code_lines(file.read_text()), 1):
            if old.search(line):
                old_hits.append((file, number, old.findall(line)))
            if re.search(r"(?<!\w)norm_disc_eq_one(?!\w)", line):
                hits.append(f"{file.relative_to(checkout / PROJECT)}:{number}")
    print("External textual calls to norm_disc_eq_one:", *hits, sep="\n  ")
    assert len(hits) == 3
    assert not old_hits, old_hits
    print("No external source code names the removed intermediate declarations.")
    print("Pinned blob, patch context and endpoint signature match.")
