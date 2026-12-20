"""Compute central fees by summing distinct witness types."""
from fractions import Fraction


def check():
    count = 0
    for date in range(29, 37):
        for inner in (False, True):
            for reused in (False, True):
                if inner:
                    choices = [Fraction(1, 512), Fraction(2, 512)] if reused else [Fraction(1, 2), 1]
                    fee = Fraction(3, 512) if reused else Fraction(3, 2)
                else:
                    choices = [Fraction(1, 256 if date == 36 else 512) if reused else 1]
                    fee = Fraction(1, 2)**(9-max(0, date-35)) if reused else 1
                assert sum(choices) == fee
                count += 1
    print(count, "central fees")


if __name__ == "__main__":
    check()
