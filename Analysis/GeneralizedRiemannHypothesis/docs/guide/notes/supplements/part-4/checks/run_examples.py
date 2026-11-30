"""Run the mathematical examples included with the report using Python 3.9 or later."""
from pathlib import Path
import subprocess
import sys

here = Path(__file__).resolve().parent
for name in ('normalization_checks', 'analytic_checks', 'transport_checks', 'frame_energy_checks'):
    print(f'\n{name}', flush=True)
    subprocess.run([sys.executable, str(here / f'{name}.py')], check=True)
