"""Check the owner return allowance, slot debit and terminal reserve."""


def check():
    count = 0
    for length in range(1, 70):
        for slots in (length, length+1, 1150000):
            budget = 2**36-84845
            spent = 0
            for j in range(length):
                assert length-j <= slots-j
                assert (slots-j-1 == 0) <= (j+1 == length)
                cost = j*j + 40 + 12179 + 25
                budget -= cost
                spent += cost
                assert budget >= 0 and budget+spent+84845 == 2**36
                count += 1
    print(count, "owner debit and prefix checks")


if __name__ == "__main__":
    check()
