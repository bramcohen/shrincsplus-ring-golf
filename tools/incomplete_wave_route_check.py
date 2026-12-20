"""Check that the route includes the whole terminal owner set."""
from itertools import product


def check():
    count = 0
    for states in product(range(8), repeat=5):
        k, v, e, f, y, rv, rf, _ = [
            {i for i, c in enumerate(states) if c == j} for j in range(8)]
        owners = k | v | rv
        repairs = e | f | rf
        terminal = k | y | rv | rf
        early = owners | e
        late = f | rf | (terminal - (owners | repairs))
        assert early.isdisjoint(late)
        assert terminal <= early | late == owners | repairs | terminal
        count += 1
    print(count, "terminal owner inclusions checked")


if __name__ == "__main__":
    check()
