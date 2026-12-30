#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
bash lean.sh --version
mkdir -p work/build
for module in Fourier FourierBound Layers Upper102 Seed88; do
    echo "Checking $module"
    bash lean.sh -o "work/build/$module.olean" "$module.lean"
done
bash lean.sh Audit.lean | tee work/audit.txt
python3 - <<'PY'
from pathlib import Path
audit = Path('work/audit.txt').read_text().splitlines()
assert len(audit) == Path('Audit.lean').read_text().count('#print axioms')
for line in audit:
    if line.endswith('does not depend on any axioms'): continue
    assert 'depends on axioms: [' in line and line.endswith(']'), line
    assert set(line.split('[')[-1][:-1].split(', ')) <= {'propext', 'Classical.choice', 'Quot.sound'}, line
print('Axiom check passed.')
PY
g++ -O3 -std=c++17 -Wall -Wextra -Werror Square19.cpp -o work/square
work/square
g++ -O3 -std=c++17 -Wall -Wextra -Werror Bernstein.cpp -o work/check
OPENBLAS_NUM_THREADS=1 python3 Prepare.py > work/tensors.bin
work/check < work/tensors.bin
