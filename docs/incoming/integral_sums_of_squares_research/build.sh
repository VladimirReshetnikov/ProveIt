#!/bin/sh
set -eu
cd "$(dirname "$0")"
python3 code/build_pdf.py
