#!/bin/sh
# After `lake exe cache get`: build the N12 package, audit its axioms, recompute the numbers
# quoted in the note and run the numerical checks of Section 9.
set -eu
cd "$(dirname "$0")"
lake env lean --version
lake build
audit=$(lake env lean Audit.lean 2>&1) || { printf '%s\n' "$audit" >&2; exit 1; }
printf '%s\n' "$audit"
printf '%s\n' "$audit" | grep -q '^Checked [0-9]* declarations' || { echo "Audit did not run" >&2; exit 1; }
python3 -B check_numbers.py
python3 -B check_composition.py
python3 -B check_entangled.py
python3 -B check_perfect.py
python3 -B check_two_copies.py
python3 -B check_tiles.py
