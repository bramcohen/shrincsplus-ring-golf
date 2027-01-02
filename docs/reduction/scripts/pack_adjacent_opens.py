"""Measure combining adjacent plain open commands within the same scope."""

from collections import Counter
import hashlib
import json
from pathlib import Path
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[3] / "generators"))
from MinSyntaxR1 import LEAN_KEYWORDS, tokenize_lean


IDENTIFIER = r"[A-Za-z_][A-Za-z0-9_']*"
NAMESPACE = rf"{IDENTIFIER}(?:\.{IDENTIFIER})*"
PLAIN_OPEN = re.compile(rf"open (?P<names>{NAMESPACE}(?: {NAMESPACE})*)\n")


def compact(source):
    # Quoted syntax and raw strings need parser-aware handling beyond this screen.
    if (
        "\r" in source
        or not source.endswith("\n")
        or chr(96) in source
        or re.search(r'(?<![A-Za-z0-9_])r#*"', source)
        or '"' * 3 in source
    ):
        return source, 0
    lines = [line + "\n" for line in source[:-1].split("\n")]
    # Supply no candidate lines from inside literals, comments or quoted names.
    opaque_lines = set()
    last_token_by_line = {}
    first_token_by_line = {}
    line_number = 0
    for kind, text in tokenize_lean(source):
        newlines = text.count("\n")
        if kind in {"comment", "str", "char", "qident"}:
            opaque_lines.update(range(line_number, line_number + newlines + 1))
        if kind not in {"nl", "ws", "comment"}:
            first_token_by_line.setdefault(line_number, text)
            last_token_by_line[line_number + newlines] = text
        line_number += newlines
    next_command_line = [None] * len(lines)
    following_index = None
    for index in reversed(range(len(lines))):
        next_command_line[index] = following_index
        if index in first_token_by_line:
            following_index = index
    candidates = []
    previous = None
    for index, line in enumerate(lines):
        preceded_by_local_command = previous == "in"
        previous = last_token_by_line.get(index, previous)
        match = PLAIN_OPEN.fullmatch(line)
        if match is None or index in opaque_lines or preceded_by_local_command:
            candidates.append(None)
            continue
        names = match["names"].split()
        if any(name in LEAN_KEYWORDS or name in {"hiding", "renaming", "scoped"} for name in names):
            candidates.append(None)
            continue
        # A following indented line might continue the existing command.
        if (next_index := next_command_line[index]) is not None:
            following = lines[next_index]
            if following.startswith((" ", "\t", "(")) or re.match(r"(in|hiding|renaming)\b", following):
                candidates.append(None)
                continue
        candidates.append(match["names"])
    output = []
    merged = 0
    index = 0
    while index < len(lines):
        if candidates[index] is None:
            output.append(lines[index])
            index += 1
            continue
        end = index + 1
        while end < len(lines) and candidates[end] is not None:
            end += 1
        output.append("open " + " ".join(candidates[index:end]) + "\n")
        merged += end - index - 1
        index = end
    return "".join(output), merged


def self_check():
    plain = "section\nopen First\nopen First.Second\nend\n"
    assert compact(plain) == ("section\nopen First First.Second\nend\n", 1)
    scoped = "open scoped First\nopen Second\n"
    assert compact(scoped) == (scoped, 0)
    local = "set_option autoImplicit false in\n/- scope applies to the next command -/\nopen First\nopen Second\n"
    assert compact(local) == (local, 0)
    continued = "open First\nopen Second\n-- comment\nin\n#check Nat\n"
    assert compact(continued) == (continued, 0)
    commented = "/-\nopen First\nopen Second\n-/\n"
    assert compact(commented) == (commented, 0)
    quoted = 'def s := "first line\u2028\nopen First\nopen Second\n"\n'
    assert compact(quoted) == (quoted, 0)
    print("Adjacent open replay: 6 cases passed")


def main():
    if sys.argv[1:] == ["--self-check"]:
        self_check()
        return
    baseline, summary, output = map(Path, sys.argv[1:])
    pack = json.loads(summary.read_text())["stages"]["r2_pack"]
    protected = {entry.rsplit(".", 1)[-1] + ".lean" for entry in pack["root_entries"]}
    output.mkdir(exist_ok=False)
    stats = Counter()
    digest = hashlib.sha256()
    paths = sorted(baseline.glob("ShrincsGolfCandidate/*.lean"))
    paths += [baseline / "claim.json", baseline / "Solution.lean"]
    for before in paths:
        relative = before.relative_to(baseline)
        after = output / relative
        after.parent.mkdir(exist_ok=True)
        original = before.read_bytes()
        updated = original
        if before.name in {"Solution.lean", "claim.json"} | protected:
            stats["protected_files"] += 1
        elif b"\nopen " in original:
            transformed, merged = compact(original.decode())
            updated = transformed.encode()
            assert len(original) - len(updated) == 5 * merged
            stats["merged_commands"] += merged
            stats["changed_files"] += bool(merged)
        after.write_bytes(updated)
        stats["before"] += len(original)
        stats["after"] += len(updated)
        digest.update(f"{hashlib.sha256(updated).hexdigest()}  {relative.as_posix()}\n".encode())
    assert stats["before"] == pack["packed_bytes"]
    print(dict(stats))
    print("digest", digest.hexdigest())


if __name__ == "__main__":
    main()
