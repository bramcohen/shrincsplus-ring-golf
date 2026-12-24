"""Reproduce the negative checks for three finite accounting examples.

Python 3.11+, standard library. Run with -IB. The siblings are pinned
and checked unchanged first. Each test then makes one in-memory edit
at the first occurrence of the specified text. Only an assertion failure
in the changed example counts as a rejection. Files are never rewritten.
"""

from contextlib import redirect_stdout
from hashlib import sha256
from io import StringIO
from pathlib import Path

if not __debug__:
    raise RuntimeError("Run without -O")

PROJECTION = [
    ("m = min(left, right)", "m = left if right else 0"),
    ("m / left * p * ok / right", "m / left * p / right"),
    ("if any(tape[i] for i in assigned):", "if False:"),
    ("if out == raw[:i] and reply:", "if reply:"),
    ("if recognized else set()", "if True else set()"),
    ("F(size, n)) for x in h", "F(1, n)) for x in h"),
    ("1 - F(size, n)", "F(size, n)"),
    ("in (1, 4)", "in (2, 4)"),
]

SALT = [
    ("2**59 + 131", "2**58 + 131"),
    ("r = 1 - (x - f)", "r = 1 - x"),
    ("1 - seen)", "1 + seen)"),
    ("p in distinct", "p in distinct and first!=0"),
    ("if hidden == idx", "if hidden == (idx+1)%P"),
    ("distinct = set(indices)", "distinct = set(indices[:1])"),
    ("if i is not None", "if i and i is not None"),
    ("audit + credit - side", "audit + credit - abs(side)"),
    ("strike = int(label in compared)", "strike = int(label in compared[:-1])"),
    ("audit + visits - side", "audit + visits + side"),
    ("audit + visits - distinct <=", "audit + visits <="),
    ('elif op == "other":', 'elif op in ("check","other"):'),
]

PAID = [
    ("reversed(range(len(w)))", "range(len(w))"),
    ("for i in range(len(w)):", "for i in reversed(range(len(w))):"),
    ("k for k in available if k != cell", "k for k in available"),
    ("if c >= 1", "if c > 1"),
    ("- max(0, c - 1)", "+ max(0, c - 1)"),
    ("fee < kept and", "fee < F(kept,2) and"),
    ("fee < kept and", "fee < kept and False and"),
    ('k in "RY"', 'k in "R"'),
    ('k in "XY"', 'k in "Y"'),
    ("no_mark *= F(1, 3)", "no_mark *= F(2, 3)"),
    ("loss or stop is not None", "loss"),
    ("(v - keep) * q", "v * q"),
    ("3 * keep - receipt + credit", "3 * keep + receipt + credit"),
    ("4, 2**272", "3, 2**272"),
]


def run(name, source):
    buf = StringIO()
    with redirect_stdout(buf):
        exec(compile(source, name, "exec"), {"__name__": "__main__"})
    return sha256(buf.getvalue().encode()).hexdigest()


def check(stem, source_hash, output_hash, edits):
    path = Path(__file__).with_name(f"Uniform2754WorkerThree{stem}.py")
    src = path.read_text(encoding="utf-8")
    assert sha256(src.encode()).hexdigest() == source_hash, path.name
    assert run(path.name, src) == output_hash, stem
    assert len(set(edits)) == len(edits)
    for i, (before, after) in enumerate(edits, 1):
        assert before in src and before != after, (stem, i, before)
        try:
            run(path.name, src.replace(before, after, 1))
        except AssertionError:
            continue
        raise AssertionError((stem, i, "edit survived", before, after))
    print(stem, "unchanged hash verified, rejected", len(edits))


if __name__ == "__main__":
    check(
        "Projection",
        "01b9de96f93889e8d458c706646a5544ff175e62d1205baf7214ca972a597f1c",
        "4d7693aadc435f6bfe2aeef335e04dd3311f659bca9e3cedfee548e886c8566a",
        PROJECTION,
    )
    check(
        "Salt",
        "917ffa37cf11727b1c71043c49e3af89c5f9aff5cce7c9d7b5932871e6206c5c",
        "692312cc588c74f135033966f370091e43492ca4ca076b1ac9ebacde8693b10c",
        SALT,
    )
    check(
        "Paid",
        "d6bedf34fc2726b2b047f7df74421c9948fc295e4d9e874e89128c5ec05a2724",
        "76a6234e7171747fb69867ba15301eb3722bd8f1487d39acee926c22b0f30228",
        PAID,
    )
