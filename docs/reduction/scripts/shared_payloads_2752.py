"""RA-71: expand bank aliases and compare every profile restore argument."""
import re
import subprocess

BANK = "dd59349ef4b655f73d1dc12736acd291f0cee5bd"
PROFILE = "7ef50ea66b5ac3973b73333dbfe71e46e1a0d645"


def git(*args):
    return subprocess.check_output(["git", *args], text=True)


def files(pin, names):
    paths = ["src/Uniform2754" + name + ".lean" for name in names]
    assert set(git("diff", "--name-only", pin+"^", pin).splitlines()) == set(paths)
    for path in paths:
        old, new = [git("show", ref+":"+path) for ref in (pin+"^", pin)]
        assert "\\" not in old + new
        print(path, len(old.encode()), len(new.encode()), old.count("eval%"), new.count("eval%"))
        yield old, new


def banks():
    (old, new), = files(BANK, ["LateProductBanks"])
    defs = re.compile(r'^private def (b\d+) : List Params := (eval% decP "[^"]*")\n', re.M)
    aliases = dict(defs.findall(new))
    assert len(aliases) == len(set(aliases.values())) == 38
    text = defs.sub("", new).replace("\n\n\ndef banks", "\n\ndef banks")
    expanded, count = re.subn(r"=> (b\d+)$", lambda m: "=> " + aliases[m[1]], text, flags=re.M)
    assert count == 132 and expanded == old
    print("bank branches", count, "distinct", len(aliases))


def unpack(text, shift):
    value = 0
    for c in text:
        n = ord(c)
        digit = n - (37 if n > 92 else 36 if n > 45 else 35)
        assert 0 <= digit < 90
        value = value * 90 + digit
    return value << int(shift)


def normalize(text):
    # The pinned files have no escapes. A scanner-safe split joins two literals.
    text = re.sub(r'\("([^"]*)" \+\+ "([^"]*)"\)', r'"\1\2"', text)
    return re.sub(r'\(eval% b91Nat "([^"]*)" (\d+)\)',
                  lambda m: hex(unpack(m[1], m[2])), text)


def profiles():
    decoder = git("show", PROFILE + ":src/ShrinkProfile2752.lean")
    assert """def b91Nat (s : String) (tz : Nat) : Nat :=
  (s.foldl (fun acc c =>
    let n := c.toNat
    acc * 90 + (if n > 92 then n - 37 else if n > 45 then n - 36 else n - 35)) 0) <<< tz""" in decoder
    pins = [(n, b) for n in (17, 28) for b in (7, 9)]
    names = [f"PairedLowProfile{n}B{b}" for n, b in pins]
    for (size, bank), (old, new) in zip(pins, files(PROFILE, names), strict=True):
        old, new = normalize(old), normalize(new)
        header = "def high : Table := fun k d i =>\n"
        prior, rows = old.split(header)
        prefix, compressed = new.split(header)
        if bank == 9:
            extra = f"import Uniform2754PairedLowProfile{size}B7\n"
            assert prefix.startswith(extra)
            prefix = prefix[len(extra):]
        assert prefix.startswith(prior)
        additions = prefix[len(prior):].splitlines()
        assert additions.pop(0) == "private def n0 (s : String) := b91Nat s 0"
        assert additions.pop(0) == (
            "private def m (n : Nat) (i : Bool) (g w z : Nat) := restore (20*n+365) (3*n+3) "
            "g w (if i then (((1<<<(3*n))-1)/7)*4 else (1<<<(3*n+1))-1) z")
        factors = {}
        if bank == 7:
            payloads = {}
            start = additions.index("namespace Z")
            assert additions[-2:] == ["end Z", "open Z"]
            assert all(line.startswith("private def g") for line in additions[:start])
            assert all(line.startswith("def p") for line in additions[start+1:-2])
            additions = additions[:start] + additions[start+1:-2]
        else:
            assert additions.pop() == f"open Profile{size}B7.Z"
        for line in additions:
            match = re.fullmatch(r'(private def g|def p)(\d+) := eval% n0 "([^"]*)"', line)
            assert match, line[:60]
            target = factors if match[1].endswith("g") else payloads
            assert target is factors or bank == 7
            assert match[2] not in target
            target[match[2]] = unpack(match[3], 0)
        assert compressed.startswith("  let f := m (k+d) i\n")
        lhs = rows.splitlines()
        rhs = compressed.splitlines()[1:]
        checked = shared = 0
        for a, b in zip(lhs, rhs, strict=True):
            if not re.match(r"  \| \d", a):
                assert a == b
                continue
            key, original = a.split(" => ")
            new_key, replacement = b.split(" => ")
            assert key == new_key
            k, d, flag = key[4:].split(",")
            n = int(k) + int(d)
            assert flag in ("false", "true")
            mask = ((1 << (3*n))-1)//7*4 if flag == "true" else (1 << (3*n+1))-1
            g, w, z = replacement.removeprefix("f ").split()
            if g.startswith("("):
                index, shift = re.fullmatch(r"\(g(\d+)<<<(\d+)\)", g).groups()
                g = factors[index] << int(shift)
            else:
                g = int(g, 0)
            if z.startswith("p"):
                z = payloads[z[1:]]
                shared += 1
            else:
                z = int(z, 0)
            name, *args = original.split()
            assert name == "restore" and replacement.startswith("f ")
            assert [int(x, 0) for x in args] == [20*n+365, 3*n+3, g, int(w), mask, z], key
            checked += 1
        print("rows", checked, "named payloads", shared, "factors", len(factors))


if __name__ == "__main__":
    banks()
    profiles()
