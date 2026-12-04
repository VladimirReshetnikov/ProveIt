"""Run all independent checks and save an explicit, reproducible validation receipt."""
import hashlib
import io
import json
import platform
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))
sys.path.insert(0, str(ROOT / "tests"))


def main():
    suite = unittest.defaultTestLoader.discover(str(ROOT / "tests"))
    log = io.StringIO()
    result = unittest.TextTestRunner(stream=log, verbosity=2).run(suite)
    text = log.getvalue()
    print(text, end="")
    (ROOT / "results").mkdir(exist_ok=True)
    (ROOT / "results/validation.log").write_text(text)
    import test_canopybridge
    receipt = {
        "success": result.wasSuccessful(),
        "tests_run": result.testsRun,
        "failures": len(result.failures),
        "errors": len(result.errors),
        "skipped": len(result.skipped),
        "python": sys.version,
        "platform": platform.platform(),
        "randomized_metrics": test_canopybridge.METRICS,
        "independent_minimum_assignment_instances": 150,
        "independent_primal_dual_instances": 100,
        "formal_verification": False,
        "sha256": {str(path.relative_to(ROOT)): hashlib.sha256(path.read_bytes()).hexdigest()
                   for path in sorted(list((ROOT / "src").glob("*.py")) +
                                      list((ROOT / "tests").glob("*.py")))}
    }
    (ROOT / "results/validation.json").write_text(json.dumps(receipt, indent=2) + "\n")
    if not result.wasSuccessful():
        raise SystemExit(1)
    metrics = test_canopybridge.METRICS
    rows = [
        ("Unittest cases", result.testsRun),
        ("Random branching updates", metrics["random_branch_updates"]),
        ("Exact randomized distance comparisons", metrics["exact_random_distance_comparisons"]),
        ("Independent minimum-assignment instances", 150),
        ("Independent primal--dual certificates", 100),
    ]
    lines = [r"\begin{table}[ht]\centering\small",
             r"\caption{Executed validation checks; all passed.}",
             r"\begin{tabular}{@{}lr@{}}\toprule",
             r"Check & Count\\\midrule"]
    lines += [label + " & " + f"{count:,}" + r"\\" for label, count in rows]
    lines += [r"\bottomrule\end{tabular}\end{table}", ""]
    (ROOT / "paper/validation_table.tex").write_text("\n".join(lines))


if __name__ == "__main__":
    main()
