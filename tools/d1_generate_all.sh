#!/bin/sh
# Recreate the D1 modules omitted from Git without writing to the source tree.
set -eu
if [ "$#" -ne 1 ] || [ -z "$1" ]; then
    echo "usage: $0 OUT" >&2
    exit 2
fi
tools=$(CDPATH= cd "$(dirname "$0")" && pwd)
exec "${D1_PYTHON:-python3}" -I -B - "$tools" "$1" <<'PY'
from contextlib import redirect_stdout
from hashlib import sha256
from pathlib import Path
import runpy
import shutil
import sys
import tempfile

tools = Path(sys.argv[1])
out = Path(sys.argv[2])
manifest = tools.parent / "docs" / "d1_generated.sha256"
generators = (
    "rank_columns", "rank_runs", "rank_cache", "rank_prices", "jump_rows",
    "mask_routes", "short_rows", "quiet_rows", "fourth_rows", "fifth_rows",
    "single_moments", "fourth_moments",
)

# The individual generators resolve src/ relative to tools/. Give them a fresh
# tree with only their alphabet and pool inputs, even when OUT is populated.
with tempfile.TemporaryDirectory() as tmp:
    stage = Path(tmp) / "src"
    scripts = Path(tmp) / "tools"
    stage.mkdir()
    scripts.mkdir()
    for name in ("Alias29Alphabet.lean", "Alias29Pooled.lean"):
        shutil.copyfile(tools.parent / "src" / name, stage / name)
    runs = tools.parent / "src" / "AlphabetRuns2752.lean"
    if runs.is_file():
        shutil.copyfile(runs, stage / runs.name)
    for name in generators:
        shutil.copyfile(tools / f"d1_{name}.py", scripts / f"d1_{name}.py")
    sys.path[:0] = [str(scripts), str(tools)]
    from d1_tariffs import statement
    (stage / "Uniform2754IncompleteD1Catalog.lean").write_text(statement() + "\n", encoding="utf-8")
    for name in generators:
        script = scripts / f"d1_{name}.py"
        sys.argv = [str(script), "--write"]
        with redirect_stdout(sys.stderr):
            runpy.run_path(str(script), run_name="__main__")

    files = sorted(stage.glob("Uniform2754IncompleteD1*.lean"))
    actual = "".join(f"{sha256(p.read_bytes()).hexdigest()}  {p.name}\n" for p in files)
    if actual != manifest.read_text(encoding="ascii"):
        from difflib import unified_diff
        sys.stderr.writelines(unified_diff(manifest.read_text().splitlines(True),
                                           actual.splitlines(True), "expected", "generated"))
        raise SystemExit("D1 generated file checksums differ")
    out.mkdir(parents=True, exist_ok=True)
    for p in files:
        dest = out / p.name
        if not dest.exists() or dest.read_bytes() != p.read_bytes():
            shutil.copyfile(p, dest)
        print(p.stem)
PY
