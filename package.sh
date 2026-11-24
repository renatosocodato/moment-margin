#!/usr/bin/env bash
set -euo pipefail

revision="${1:?Usage: bash package.sh TAG_OR_COMMIT [OUTPUT_DIRECTORY]}"
out="${2:-dist}"
commit=$(git rev-parse --verify --end-of-options "$revision^{commit}")
mkdir -p "$out"
git archive --format=zip -0 "$commit" lean > "$out/ESM_1.zip"
git archive --format=zip -0 "$commit" python > "$out/ESM_2.zip"
(cd "$out" && shasum -a 256 ESM_1.zip ESM_2.zip > SHA256SUMS)
