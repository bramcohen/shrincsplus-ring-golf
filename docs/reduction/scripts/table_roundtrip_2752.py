"""Compare RA-73 table payloads and exported declarations with their parents."""
import ast
import re
import subprocess


PIN1 = "8da6eb1616e39d82983d338291508dfbc9654194"
PIN2 = "7c4894aebcf02e050b45a4234ac74daffb0334c8"
PIN3 = "b7b9bf3b82319a1e9bc65ab81cacd547980e9cf2"
PIN4 = "c4f446779b15cf6d8836369c8f8bd13bdd0dbc0f"


def git(*args):
    return subprocess.check_output(["git", *args], text=True)


def files(pin, count):
    paths = git("diff", "--name-only", pin+"^", pin).splitlines()
    assert len(paths) == count
    saved = 0
    lost = []
    for path in paths:
        old, new = [git("show", rev+":"+path) for rev in (pin+"^", pin)]
        saved += len(old.encode()) - len(new.encode())
        pattern = r"^(?:theorem|lemma|def|abbrev|structure|inductive) (\S+)"
        before, after = [set(re.findall(pattern, text, re.M)) for text in (old, new)]
        lost.extend(sorted(before - after))
        yield path, old, new
    assert lost == (["finalWQ_eq"] if pin == PIN2 else [])
    print(pin[:10], count, "raw bytes saved", saved, "removed names", lost)


def b90(s):
    n = 0
    for ch in s:
        v = ord(ch)
        assert 35 <= v <= 126 and v not in (45, 92)
        n = n*90 + v - (35 if v < 45 else 36 if v < 92 else 37)
    return n


def payload(s, decoder):
    data = re.findall(r'eval% '+re.escape(decoder)+r' "([^"]*)"$', s, re.M)
    assert len(data) == 1
    return data[0]


def groups(s, width):
    assert len(s) % width == 0
    for i in range(0, len(s), width):
        yield tuple(map(b90, s[i:i+width]))


def loads():
    slots = cells = 0
    for path, old, new in files(PIN1, 18):
        if "CheckFast" in path:
            continue
        spec = ast.literal_eval(re.search(r"def slotSpec .*? := (.*)", old)[1])
        code = payload(new, "CheckLoadFast.decSpec")
        assert spec == [(a, b//2, b%2*90+c) for a, b, c in groups(code, 3)]
        slots += len(spec)
        cases = re.findall(r"^  \| ([01_]) => (\[.*?^  \])", old, re.S | re.M)
        assert [k for k, _ in cases] == ["0", "1", "_"]
        rows = []
        for s in payload(new, "CheckLoadFast.decRLE").split("!"):
            rows.append([v for v, n in groups(s, 2) for _ in range(n)])
        assert len(rows) == 24
        assert [ast.literal_eval(x) for _, x in cases] == [rows[:8], rows[8:16], rows[16:]]
        assert """  | 0 => slotEJData.take 8
  | 1 => (slotEJData.drop 8).take 8
  | _ => slotEJData.drop 16""" in new
        cells += sum(map(len, rows))
    print("slot triples", slots, "cells", cells)


def book(s, packed):
    rows = []
    for part in s.split(" " if packed else ";"):
        if packed:
            count, zeros = map(b90, part[:2])
            head, value = b90(part[2:4]), b90(part[4:])
            digits = []
            while value > 1 and len(digits) < 40:
                digits.insert(0, value % 4)
                value //= 4
            digits = [0]*zeros + digits
        else:
            c, h, ds = part.split(".")
            count, head, digits = int(c), int(h), list(map(int, ds))
        row = [head]
        for d in digits:
            row.append(max(0, row[-1]-16-d))
        rows.extend([row]*count)
    return rows


def books():
    total = 0
    for path, old, new in files(PIN4, 18):
        if "FirstCheck" in path:
            continue
        rows = book(payload(old, "decXs"), False)
        assert rows == book(payload(new, "decXs"), True)
        total += len(rows)
    print("book rows", total)


def scans():
    for _, old, new in files(PIN3, 7):
        left, right = next((a, b) for a, b in zip(old.splitlines(), new.splitlines()) if a != b)
        start, end = right.split("memw")
        token = left[len(start):len(left)-len(end)]
        assert token.startswith("(repeat first") and old.replace(token, "memw") == new


def unpack(s):
    return [tuple(map(b90, row.split(" "))) for row in s.split("!")]


def tables():
    for path, old, new in files(PIN2, 4):
        if path.endswith("/HeavyFinalWeights2752.lean"):
            match = old.split("def finalWQ ")[1]
            assert re.findall(r"^  \| (\S+) => match k.val with", match, re.M) == [
                *map(str, range(16)), "_"]
            assert re.findall(r"^    \| (\S+) =>", match, re.M) == ["0", "1", "_"]*17
            pairs = [(int(n), int(d)) for n, d in re.findall(r"\((\d+) : ℚ\) / (\d+)", match)]
            raw = [row.split(" ") for row in payload(new, "decHW").split("!")]
            assert "wqRaw.getD (3 * u.val + k.val) (0, 1)" in new
            assert len(pairs) == 51
            assert pairs == [(b90(a)*5**int(e), b90("1>dRDM") << int(f)) for a, e, f in raw]
            assert "finalWQ_eq" in git("show", PIN2+":src/HeavyFinalDate2752.lean")
            print("weight ratios", len(pairs))
        elif path.endswith("/RootGuardCertTables.lean"):
            for i in range(1, 8):
                expr = re.search(f"def c{i} .* := eval% (.*)", new)[1]
                check = f"theorem d{i} : {expr} = c{i} := by decide +kernel"
                assert check in old and check in new
            print("guard expressions", 7)
        else:
            name, dec = ("direct", "dec3") if path.endswith("/Weights.lean") else ("lastRows", "dec5")
            rows = ast.literal_eval(re.search("def "+name+r" [^\n]* := (\[[^]]*\])", old)[1])
            assert rows == unpack(payload(new, dec))
            cases = re.findall(r"^  \| (\d+) => (\[.*\])$", old, re.M)
            packed = re.findall(r'^  \| (\d+) => eval% decP "([^"]*)"$', new, re.M)
            assert len(cases) == len(packed) > 0
            assert [(k, ast.literal_eval(x)) for k, x in cases] == [(k, unpack(x)) for k, x in packed]
            print(name, len(rows), "branches", len(cases), "pairs", sum(len(unpack(x)) for _, x in packed))


tables()
scans()
loads()
books()
