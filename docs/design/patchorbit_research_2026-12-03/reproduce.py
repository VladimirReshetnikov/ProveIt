"""Run the exact checks and regenerate operation-count data.

No external packages are required. Figure regeneration is a separate,
optional step because it requires Matplotlib.
"""
from pathlib import Path
import json
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
RESULTS = ROOT / "results"
RESULTS.mkdir(exist_ok=True)
scripts = ["test_base_graph.py", "test_patchorbit.py", "test_weighted_kernel.py",
           "example.py", "measure.py"]
summary = {}
transcript = []
for name in scripts:
    print("Running " + name, flush=True)
    run = subprocess.run([sys.executable, str(ROOT / "code" / name)],
                         cwd=ROOT, text=True, stdout=subprocess.PIPE,
                         stderr=subprocess.STDOUT)
    transcript.extend(["=== " + name + " ===\n", run.stdout, "\n"])
    for line in run.stdout.splitlines():
        for prefix in ("BASE_GRAPH_SUMMARY=", "WEIGHTED_KERNEL_SUMMARY=", "PATCHORBIT_SUMMARY="):
            if line.startswith(prefix):
                summary[prefix[:-1]] = json.loads(line[len(prefix):])
    if run.returncode:
        (RESULTS / "reproduction.log").write_text("".join(transcript))
        print(run.stdout)
        raise SystemExit(run.returncode)
    print("Passed " + name, flush=True)
summary["status"] = "passed"
summary["scripts"] = scripts
summary["python"] = sys.version
(RESULTS / "summary.json").write_text(json.dumps(summary, indent=2, sort_keys=True) + "\n")
generated = subprocess.run([sys.executable, str(ROOT / "code/write_results_section.py")],
                           cwd=ROOT, text=True, stdout=subprocess.PIPE,
                           stderr=subprocess.STDOUT)
transcript.extend(["=== write_results_section.py ===\n", generated.stdout])
(RESULTS / "reproduction.log").write_text("".join(transcript))
if generated.returncode:
    print(generated.stdout)
    raise SystemExit(generated.returncode)
print("All exact suites and structural-counter experiments passed.")

