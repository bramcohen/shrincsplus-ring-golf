"""Lower-bound declaration bytes in the 60 per-lane cap proof bodies."""
from pathlib import Path
import re


def main():
    assert __debug__
    source = (Path(__file__).resolve().parents[3]/"generators"/"AreaForward"/"side_gen.py").read_text()
    body = source[source.index("theorem probeGood"):source.index("#print axioms laneFact")]
    body = re.sub(r"/--.*?-/", "", body, flags=re.S)
    body = re.sub(r"\{[^{}]+\}", "0", body)
    assert "{" not in body and "}" not in body
    text = "".join(line+"\n" for line in body.splitlines() if line.strip() and not line.startswith("#"))
    assert len(re.findall("^theorem ",text,re.M))==7
    size = len(text.encode())
    print(size,60*size,60*size-60*650-14000)


if __name__=="__main__":
    main()
