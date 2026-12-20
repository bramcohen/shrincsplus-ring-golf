"""Check the age-to-width deduction including a missing marker."""
def check():
    count = 0
    for h in (10, 11):
        scale = 2**(h-10)
        for i in range(1, 5):
            for j in range(10-i, h+2):
                for tier in (j, j+1):
                    assert scale*1024//2**tier <= scale*2**i
                    count += 1
    print(count, "age deductions")


if __name__ == "__main__":
    check()
