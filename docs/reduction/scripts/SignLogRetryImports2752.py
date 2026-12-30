"""Check common retry declaration sites and capped import boundaries."""
from pathlib import Path
import re

src = Path(__file__).resolve().parents[3] / "src"
files = {p.stem: p.read_text() for p in src.glob("SignLog*.lean")}
declarations = {
    "structure FailurePrefix": "SignLogResumePath2752",
    "theorem region_band": "SignLogResumeWrite2752",
    "theorem refusal_prefix": "SignLogRetryRoute2752",
    "theorem LowerFrame.failure": "SignLogRetryTrace2752",
}
for declaration, expected in declarations.items():
    sites = [name for name, body in files.items()
             if re.search(r"^" + re.escape(declaration) + r"\s", body, re.M)]
    assert sites == [expected], (declaration, sites)
assert "theorem failure (" not in files["SignLogLowerFrame2752"]

def closure(name):
    seen = set()
    todo = [name]
    while todo:
        module = todo.pop()
        if module in seen:
            continue
        seen.add(module)
        path = src / (module.replace(".", "/") + ".lean")
        if path.is_file():
            todo.extend(re.findall(r"^import ([\w.]+)", path.read_text(), re.M))
    return seen

for root in ("SignLogCapFailurePrefix2752", "SignLogCapRefusalPrefix2752",
             "SignLogIndexedPrice2752", "SignLogIndexedComparison2752"):
    deps = closure(root)
    assert "SignLogJoin2752" not in deps, root
    assert "SignLogResumeContinuation2752" not in deps, root
    print(root, "independent of the earlier retry routine")

# Lower.Protected alone does not cover all path pads.
pad = 0x70D90 + 24 * 31
cursor = 0x710E0 - 24 * 4
assert (pad, cursor) == (0x71078, 0x71080)
assert not (pad < 0x70DE0 or cursor <= pad)
assert "LowerFrame.handoff out pads" in files["SignLogRetryTrace2752"]
