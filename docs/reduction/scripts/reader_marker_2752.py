"""Small exhaustive checks of the projected prefix and slot counts."""
from itertools import product

assert 26 * 119808 == 3115008
assert 26 * 2**40 * 119808 == 3115008 * 2**40


def run(tape):
    state = 0
    for _ in range(6):
        yield state
        state = (2 * state + tape[state]) % len(tape)


checked = 0
for tape in product(range(3), repeat=4):
    witness = list(run(tape))
    for place in range(len(tape)):
        n = next((t for t, q in enumerate(witness) if q == place), len(witness) - 1)
        for value in range(3):
            edit = tape[:place] + (value,) + tape[place + 1:]
            assert witness[:n + 1] == list(run(edit))[:n + 1]
            checked += 1
print("Prefix comparisons", checked)

cases = 0
for allocation in product(range(3), repeat=6):
    # Inactive, hit, or reached at two signs with three positions each.
    middle = {i for i, a in enumerate(allocation) if a == 1}
    reached = {i // 3 for i, a in enumerate(allocation) if a == 2}
    pads = {6 * r + b for r in reached for b in range(6)}
    places = sum(a != 0 for a in allocation)
    assert places <= 6
    assert 2 * places <= len(pads) + 2 * len(middle)
    cases += 1
print("Slot assignments", cases)
