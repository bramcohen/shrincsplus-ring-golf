"""Arithmetic of the HT3 call prefix in KeygenCallFloor2752.md."""


def main():
    sizes = [min(12, 412 - 12 * g) for g in range(35)]
    assert sizes == [12] * 34 + [4]
    assert sum(sizes) == 412
    per_leaf = sum(41 if d == 0 else 42 for d in range(22))
    assert per_leaf == 923
    coefficients = sum(z + 1 for z in sizes)
    assert coefficients == 447
    tree = sum(z + 1 + z * per_leaf for z in sizes)
    assert tree == 380723
    assert tree < 380724 == tree + 1
    keygen = 12 + 29215287 + 61149
    signer = 4 + 4 + 31165283 + 61149
    assert keygen == 29276448 < 2**36
    assert signer == 31226440 < 2**36
    print(f"tree calls {tree}, through first parent {tree + 1}")
    print(f"step bounds keygen {keygen}, signer {signer}")


if __name__ == "__main__":
    main()
