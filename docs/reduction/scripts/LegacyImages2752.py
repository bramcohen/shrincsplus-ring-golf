"""Check the original signer's size from its packed code and payload lengths."""
from pathlib import Path
import re


def length(text, name, width):
    body = text.split(f"def {name} :", 1)[1].split("def ", 1)[0]
    blocks = re.findall(rf"blocks {width} (\d+) \[([^\]]*)\]", body)
    return sum(int(n) * len(re.findall(r"0x[0-9a-fA-F]+", block))
               for n, block in blocks)


src = Path(__file__).resolve().parents[3] / "src"
text = (src / "SignImage2752.lean").read_text()
words = length(text, "code", 32)
data = length(text, "payload", 8)
assert (words, data, 4 * words + data) == (7964, 40960, 72816)
print(f"{words} instruction words, {data} data bytes, {4 * words + data} bytes total")
