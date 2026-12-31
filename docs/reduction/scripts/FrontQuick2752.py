"""Regenerate the 44 proof bodies from the pilot tip."""
import hashlib
from pathlib import Path
import re
import subprocess

base = "8678c7e5ce0f800daccd9cd638b6ed01f1b63c81"
digest = hashlib.sha256()
seen = []
for j in range(6):
    path = Path(f"src/Uniform2752InteriorBandSieveSetsData{j}.lean")
    old = subprocess.check_output(["git", "show", f"{base}:{path}"]).decode()
    seen.extend(map(int, re.findall(r"^theorem il(\d+) ", old, re.M)))
    new = re.sub(r"^(theorem il\d+ .* := by) decide \+kernel$",
                 r"\1\n  rw [← quickProfile_eq arcsL]\n  decide +kernel", old, flags=re.M)
    assert new.count("rw [← quickProfile_eq arcsL]") == old.count("theorem il")
    assert new.replace("\n  rw [← quickProfile_eq arcsL]\n  decide", " decide") == old
    path.write_bytes(new.encode())
    digest.update(path.read_bytes())
assert sorted(seen) == list(range(44))
print(digest.hexdigest())
