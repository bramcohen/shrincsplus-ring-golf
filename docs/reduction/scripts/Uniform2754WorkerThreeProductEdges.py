"""Decode the two Product rank banks and check their low-bit-first addressing."""

import re


def addresses(text, common, pilot, decl):
    if pilot:
        slots, width, suffix = 64, 7, "_6_16"
        leaf, bank = "rankGroupLeaf6_16", "eBank6_16"
        idx, inv, encode = "groupIdx6", "shapeFromCompactIdx", "shapeCompactIdx"
        shapes = (0, 1, 4, 5)
    else:
        slots, width, suffix = 128, 9, ""
        leaf, bank = "sharedRankGroupLeaf", "sharedEBank"
        idx, inv, encode = "groupIdx", "shapeFromCompactIdx5", "shapeCompactIdx5"
        shapes = (0, 1, 2, 4, 5)
    limit = len(shapes) * 3 * width * 5
    assert 4 * slots < limit <= 8 * slots

    def compact(tag, arg, values):
        body = "".join(f"if {arg} = {k} then {v} else " for k, v in values[:-1])
        return f"def {tag} ({arg} : ℕ) : ℕ := " + body + str(values[-1][1])

    c = " ".join(common.split())
    assert compact(encode, "sh", list(zip(shapes, range(len(shapes))))) in c
    assert compact(inv, "si", list(enumerate(shapes))) in c
    assert (
        f"def {idx} (sh role k m : ℕ) : ℕ := (({encode} sh * 3 + role) * {width} + k) * 5 + m"
        in c
    )
    source = " ".join(text.split())
    decoder = f"""def {leaf} (idx : ℕ) : List CompactEdge :=
        if idx ≥ {limit} then [] else
        let m := idx % 5
        let q1 := idx / 5
        let k := q1 % {width}
        let q2 := q1 / {width}
        let role := q2 % 3
        let sh := {inv} (q2 / 3)
        parseRankGroup ({decl} sh role k m)"""
    assert " ".join(decoder.split()) in source

    def tree(index, stride):
        if stride == slots:
            key = f"eSub_{index}{suffix}"
            assert (
                f"def {key} : EdgeBank := eval% EdgeBank.build {leaf} 3 {index} {stride} "
                in source
            )
            return key
        return f"(.bit {tree(index, stride*2)} {tree(index+stride, stride*2)})"

    assert f"def {bank} : EdgeBank := {tree(0,1)} " in source
    return shapes, width


def unpack(root, name, decl):
    text = (root / "src" / f"Uniform2752FinalPProduct{name}.lean").read_text()
    pilot = name.startswith("Cell")
    common = (
        text
        if pilot
        else (root / "src/Uniform2752FinalPProductCellCommon.lean").read_text()
    )
    shapes, width = addresses(text, common, pilot, decl)
    raw = text.split(f"def {decl} :", 1)[1].split("  | _, _, _, _ => []", 1)[0]
    groups = re.findall(r"\| ([0-9, ]+) => \[([^\]]*)\]", raw)
    assert raw.count("=>") == len(groups)
    result = {}
    seen = set()
    for key, body in groups:
        group = tuple(map(int, key.split(", ")))
        assert len(group) == 4 and group not in seen
        shape, role, k, m = group
        assert shape in shapes and role < 3 and k < width and m < 5
        seen.add(group)
        if not body:
            continue
        for word in body.split(","):
            value = int(word, 16)
            a, b = value & 15, (value >> 4) & 15
            mask = (value >> 8) & ((1 << 21) - 1)
            value >>= 29
            digits = [0] * 21
            for i in range(21):
                if mask >> i & 1:
                    value, digits[i] = divmod(value, 1 << 60)
                    assert digits[i]
            key = group + (a, b)
            assert value == 0 and key not in result
            result[key] = digits
    return result


def compare(rows, root):
    shared = unpack(root, "EBankDefs", "sharedRawRankGroup")
    assert shared == {k: v for k, v in rows.items() if k[0] != 3}
    pilot = unpack(root, "Cell6_16Defs", "rawRankGroup6_16")
    assert pilot == {
        k: v
        for k, v in shared.items()
        if k[0] != 2 and k[2] + k[3] <= 6 and (k[1] != 1 or k[3] == 1)
    }
    print("Matched shared edges", len(shared), "pilot edges", len(pilot))
