#!/bin/sh
# Build the N12 package, audit its axioms and recompute the numbers quoted in the note.
set -eu
cd "$(dirname "$0")"
lake env lean --version
lake build
audit=$(lake env lean Audit.lean 2>&1) || { printf '%s\n' "$audit" >&2; exit 1; }
printf '%s\n' "$audit"
printf '%s\n' "$audit" | grep -q '^Checked [0-9]* declarations' || { echo "Audit did not run" >&2; exit 1; }
python3 -B check_numbers.py
