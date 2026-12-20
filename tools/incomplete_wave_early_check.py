"""Check separation for the next early repair class including both edge tags."""
def check():
    count = 0
    for previous in range(4):
        for next_slot in range(4, 8):
            for generation in range(8-next_slot):
                for edge in (0, 1):
                    if next_slot+generation+edge >= 8:
                        continue
                    assert next_slot-previous+generation <= 7
                    assert generation <= 3
                    count += 1
    print(count, "early repair dates")


if __name__ == "__main__":
    check()
