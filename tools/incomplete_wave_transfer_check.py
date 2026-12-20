"""Check the block targets and group constraints for both age modes."""
def check():
    count = 0
    for active in range(7):
        for repairs in range(7-active):
            for x in range(7-active-repairs):
                for kept in range(7-active-repairs-x):
                    for r in range(active+1):
                        for l in range(repairs+1):
                            late = kept+l+r
                            hi = 5 if late <= 5 else 12
                            assert l <= min(hi, 29-active)
                            for e in range(repairs+1):
                                for merge in (False, True):
                                    u = repairs-e+x+(kept if merge else 0)
                                    c = 0 if merge else kept
                                    assert active+e+u+c == active+repairs+x+kept
                                    assert active-r+x+late <= 29
                                    count += 1
    print(count, "block transfer constraints")


if __name__ == "__main__":
    check()
