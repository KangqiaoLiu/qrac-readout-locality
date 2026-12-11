#!/usr/bin/env bash
# With the pinned Lean and Mathlib already available:
# lake env bash /absolute/path/to/formalization/verify_endpoints.sh
set -euo pipefail
here="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
mode="${1:-all}"
if [[ "$mode" == finite || "$mode" == all ]]; then
  (
    cd "$here/stage1"
    B="$(mktemp -d)"
    trap 'rm -rf "$B"' EXIT
    export LEAN_PATH="$B${LEAN_PATH:+:$LEAN_PATH}"
    lean --version
    for m in TwoProbe GraphCodeBridge CertificateAgrees SemanticN HammingFromRank LocalCode LocalCodeExact UniformSyndrome QRACSharedSymmetry ProtocolEndpoint Main; do
      printf '$ lean -j 1 -o <build>/%s.olean %s.lean\n' "$m" "$m"
      lean -j 1 -o "$B/$m.olean" "$m.lean"
    done
    cd "$here/one_probe"
    for m in OneProbeOperational OneProbeMeasure SharpProbeBudget; do
      printf '$ lean -j 1 -o <build>/%s.olean %s.lean\n' "$m" "$m"
      lean -j 1 -o "$B/$m.olean" "$m.lean"
    done
    echo 'Finite endpoints compiled from a clean directory.'
  )
fi
if [[ "$mode" == logarithmic || "$mode" == all ]]; then
  python3 "$here/verify_logarithmic.py" --endpoint LogarithmicLimit --endpoint LeastViolationEndpoint
fi
