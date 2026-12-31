"""Compare status, remaining refusal budget and suffix viability."""
from itertools import product


def won(seq, budget):
    if not seq or not budget:
        return False
    match, hit = seq[0]
    return (match and hit) or won(seq[1:], budget-int(match))


def check():
    checks = wins = 0
    for n in range(1, 7):
        for seq in product(((False, False), (True, False), (True, True)), repeat=n):
            match, hit = seq[0]
            for pad in range(14):
                nxt = pad + int(match and not hit)
                status = 1 if hit else (4 if nxt == 14 else 0)
                ok = won(seq, 14-pad)
                assert ok == (status == 1 or (status == 0 and won(seq[1:], 14-nxt)))
                if ok and status != 1:
                    assert status == 0 and nxt < 14 and seq[1:]
                wins += ok
                checks += 1
    print(checks, "callback cases,", wins, "successful sequences")


if __name__ == "__main__":
    check()
