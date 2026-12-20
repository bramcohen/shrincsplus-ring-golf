"""After a silent alias, check all turns through the remaining slots."""
def check():
    count = 0
    for alias in (1024, 1025):
        pool = {alias}
        for offset in range(3):
            next_pool = set()
            for delta in pool:
                for a in (0, 1):
                    for w in (0, 1):
                        dest = (2*delta+a-w) % 2049
                        sibling = (2*delta+a-(1-w)) % 2049
                        send = (2*delta+(1-a)-(1-w)) % 2049
                        active = delta == 0 or 0 in (dest, sibling, send)
                        if offset == 0 and active:
                            continue
                        assert not active
                        next_pool.add(dest)
                        count += 1
            pool = next_pool
    print(count, "silent continuations")


if __name__ == "__main__":
    check()
