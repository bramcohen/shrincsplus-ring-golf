"""Read the three nested Lean matches and check the binary radius lookup."""

from itertools import product


def leaves(block):
    lines = iter(block.splitlines())
    entries = {}

    def read(key, variables, indent):
        assert next(lines) == f"{indent}match {variables[0]} with"
        prefix = indent + "| "
        seen = set()
        for line in lines:
            if line == prefix + "_ => 0":
                return
            assert line.startswith(prefix)
            arg, value = line[len(prefix) :].split(" =>")
            assert arg.isdecimal() and int(arg) not in seen
            seen.add(int(arg))
            branch = key + (int(arg),)
            if len(variables) == 1:
                entries[branch] = int(value, 0)
            else:
                assert value == ""
                read(branch, variables[1:], indent + "    ")
        raise ValueError(f"No default for {key}")

    read((), "jkm", "  ")
    assert next(lines, None) is None
    return entries


def banked_radii(src, tag):
    def body(signature):
        start = "\ndef " + signature + " :="
        assert src.count(start) == 1, (tag, start)
        return src.split(start)[1].split("\n\n", 1)[0].strip("\n")

    args = f"{tag} (j k m : ℕ) : ℕ"
    raw = leaves(body("rawRad" + args))
    assert all(j < 11 and k < 9 and m < 32 for j, k, m in raw)
    leaf = f"radLeaf{tag}"
    assert body(f"{leaf} (idx : ℕ) : ℕ") == (
        "  if idx ≥ 352 * 9 then 0 else\n"
        "  let m := idx % 32\n"
        "  let jk := idx / 32\n"
        f"  rawRad{tag} (jk / 9) (jk % 9) m"
    )

    # NatBank.get follows the low bit first. Build the first four levels
    # independently by partitioning the residues by parity at each depth.
    def tree(indices):
        if len(indices) == 1:
            i = indices[0]
            assert body(f"radSub_{i} : NatBank") == (
                f" eval% NatBank.build {leaf} 8 {i} 16"
            )
            return f"radSub_{i}"
        return f"(.bit {tree(indices[::2])} {tree(indices[1::2])})"

    assert body(f"radBank{tag} : NatBank") == " " + tree(range(16))
    assert body("rad" + args) == (
        f"  if j ≤ 10 ∧ k ≤ 8 ∧ m < 32 then radBank{tag}.get "
        "((j * 9 + k) * 32 + m) else 0"
    )

    data = {}
    for j, k, m in product(range(11), range(9), range(32)):
        address = (j * 9 + k) * 32 + m
        upper, lower = divmod(address, 16)
        assert upper < 2**8
        index = lower + 16 * upper
        assert index < 352 * 9
        row, col = divmod(index, 32)
        data[j, k, m] = raw.get((*divmod(row, 9), col), 0)
    return data
