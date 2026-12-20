"""Test all later positions reachable from any earlier marker in each window."""
def check():
    count = 0
    for inner in (False, True):
        for j in range(1, 10 if inner else 11):
            later = set(range(2**j+1 if inner else 2**(j-1)+1))
            for i in range(j):
                for x in range(2**i+1 if inner else 2**i//2+1):
                    for step in range(2**(j-i)):
                        y = ((1024+x)*2**(j-i)+step-1024) % 2049
                        assert y not in later
                        count += 1
    print(count, "possible marker transitions")


if __name__ == "__main__":
    check()
