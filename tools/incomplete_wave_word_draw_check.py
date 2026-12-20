"""Check the invariant for every branch of a four-slot labeled draw."""
def check():
    count = 0
    for mask in range(16):
        for active in range(5):
            taken = set(range(active))
            def visit(i, rest, chosen):
                assert rest.isdisjoint(taken | chosen.keys())
                assert len(rest)+len(chosen)+active == 6
                assert all(j < i and mask >> j & 1 for j in chosen.values())
                if i == 4:
                    return 1
                result = visit(i+1, rest, chosen)
                if mask >> i & 1:
                    for a in rest:
                        result += visit(i+1, rest-{a}, {**chosen, a:i})
                return result
            count += visit(0, set(range(6))-taken, {})
    print(count, "word continuations")


if __name__ == "__main__":
    check()
