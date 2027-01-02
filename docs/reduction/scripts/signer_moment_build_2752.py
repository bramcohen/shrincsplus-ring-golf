"""Compare the direct signer modules with their audited versions."""
from pathlib import Path
import re
import subprocess
import tomllib

NOTE = Path(__file__).resolve().parents[1] / "SignerMomentBuild2752.md"
AUDIT = "5051c1de8b29e2decace029414ad4035a3c19ab0"
GREEN = "2c59fc499d35f5dea11f179c4cab7d1dfa753c52"
OPEN_FIXES = {
    "SignLogCapMomentCutQueries2752": "calls calls_map calls_query_bind",
    "SignLogCapMomentPaidBankInduction2752": "calls calls_map",
    "SignLogCapMomentPaidBankSkip2752": "calls calls_map",
}


def read(rev, path):
    return subprocess.check_output(["git", "show", f"{rev}:{path}"], cwd=NOTE.parent)


units = set()
modules = set()
for line in NOTE.read_text().splitlines():
    if not line.startswith("| CERT.3.2.7."):
        continue
    _, unit, names, _ = line.split("|")
    unit = unit.strip()
    if unit in units or not names.strip():
        raise ValueError(unit)
    units.add(unit)
    modules.update(names.split())

expected = {f"CERT.3.2.7.U.u{i}" for i in range(1, 7)}
expected.update(f"CERT.3.2.7.0.u{i}" for i in (1, 2, 3, 6))
if units != expected:
    raise ValueError(units ^ expected)
lake = tomllib.loads(read(GREEN, "lakefile.toml").decode())
lib, = (x for x in lake["lean_lib"] if x["name"] == "Uniform2754")
renames = {
    "SignLogCapMomentPaidCanonicalBoot2752": (b"prefix", b"topPrefix"),
    "SignLogCapMomentPaidHTPassPadding2752": (b"meta", b"metadataRun"),
}
dependencies = {
    "SignLogCapMomentPaidHTPassPadding2752",
    "SignLogCapMomentPaidCanonicalBoot2752",
    "SignLogCapMomentSeedLive2752",
    "SignLogCapMomentTopTrace2752",
}
for module in sorted(modules | dependencies):
    path = f"src/{module}.lean"
    original = read(AUDIT, path)
    if module in OPEN_FIXES:
        old = f"open Uniform2752.Asked ({OPEN_FIXES[module]})\n".encode()
        if original.count(old) != 1:
            raise ValueError(f"unexpected open in {module}")
        original = original.replace(old, b"open Uniform2752.Asked (calls)\n")
    if module == "SignLogCapMomentTopTrace2752":
        old = b"import SignLogHT3LeafEntry2752\n"
        if original.count(old) != 1:
            raise ValueError("unexpected boot import")
        original = original.replace(old, b"import SignLogHT3LeafReturned2752\n")
    if module in renames:
        before, after = renames[module]
        original, count = re.subn(rb"\b" + before + rb"\b", after, original)
        if count != 3:
            raise ValueError(f"unexpected binder count in {module}")
    if original != read(GREEN, path):
        raise ValueError(f"source mismatch in {module}")
    if lib["globs"].count(module) != 1:
        raise ValueError(f"registration mismatch in {module}")

print("units", len(units), "modules", len(modules), "open fixes", len(modules & OPEN_FIXES.keys()))
print("dependencies", len(dependencies), "binder renames", len(renames))
