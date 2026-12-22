#!/bin/bash
# Generate and check the ordered start imports in a fresh directory.
set -euo pipefail
if [[ $# != 3 ]]; then
    echo 'usage: bash generators/ordered_start_stage.sh REPLAY_DIR ARCHIVE_DIR NEW_OUTPUT_DIR' >&2
    exit 1
fi
replay=$(cd "$1" && pwd)
archive=$(cd "$2" && pwd)
mkdir "$3"
out=$(cd "$3" && pwd)
repo=$(cd "$(dirname "$0")/.." && pwd)
rounded="$repo/generators/rounded"
manifest="$repo/docs/OrderedStartSum.sha256"

(cd "$archive" && shasum -a 256 -c "$rounded/archive.sha256")
(cd "$replay" && shasum -a 256 -c "$repo/docs/OrderedStartReplay.sha256")
(cd "$repo" && shasum -a 256 -c docs/OrderedStartAllocation.sha256)

# The deep allocation generator expects a local data and src directory.
work=$(mktemp -d "${TMPDIR:-/tmp}/ordered-start-deep.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
mkdir "$work/data" "$work/src"
cp "$repo/data/Uniform2754OrderedDeep.csv" "$work/data/"
(cd "$work" && python3 -I -B "$repo/generators/Uniform2754OrderedDeep.py")
mv "$work/src/Uniform2754OrderedDeepTicks.lean" "$out/"
python3 -I -B "$repo/generators/Uniform2754OrderedStart.py" \
    "$repo/data/Uniform2754OrderedStart.csv" "$out"

python3 -I -B "$repo/generators/Uniform2754OrderedStartGather.py" \
    "$replay/Uniform2754CarrierStopCells.csv" "$replay/forecast-pairs.txt" "$out"
python3 -I -B "$repo/generators/Uniform2754OrderedStartLoss.py" \
    "$replay/forecast-loss.csv" "$out"
tail -3 "$manifest" | (cd "$out" && shasum -a 256 -c -)
tail -1 "$repo/docs/OrderedStartCharge.sha256" | (cd "$out" && shasum -a 256 -c -)

python3 -B "$rounded/vectors.py" "$archive" "$out"
python3 -B "$rounded/terminal.py" "$archive" "$out"
python3 -B "$rounded/datetwelve.py" "$out"
(cd "$out" && shasum -a 256 -c "$rounded/vectors.sha256" "$rounded/terminal.sha256" "$rounded/datetwelve.sha256")
