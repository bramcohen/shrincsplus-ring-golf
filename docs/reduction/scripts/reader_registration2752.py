"""Finite case check for the registration and exchange arguments in ReaderRegistration2752."""
from itertools import product

def registration():
    checked = 0
    rates = (0, 0, 3, 0, 2)
    for kind, r, u, rp, chain, phys, fixed in product(range(5), *([range(2)] * 6)):
        presc = phys if chain else fixed
        old = ([rp] if r else []) + ([presc] if u else [])
        new_u = u or not r
        new_chain = u and chain
        new_fixed = u and fixed
        after = ([rp] if r else []) + ([phys if new_chain else new_fixed] if new_u else [])
        assert after
        if old:
            assert old == after
        if not any(old):
            for selected in after:
                rate = 1 if selected else rates[kind]
                assert rate == rates[kind]
        if not old:
            assert not new_chain and not new_fixed
        checked += 1
    return checked

def exchange():
    pairs = list(product(range(4), repeat=2))
    before = sorted(c for d, c in pairs)
    after = sorted(d for d, c in pairs)
    assert before == after
    for d in range(4):
        assert [c for t, c in pairs if t == d] != [t for t, c in pairs if t == d]
    return len(pairs)

if __name__ == "__main__":
    print(registration(), "registration cases and", exchange(), "tape and cell pairs passed")
