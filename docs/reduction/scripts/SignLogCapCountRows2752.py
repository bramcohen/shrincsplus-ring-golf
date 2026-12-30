"""Check the retained count interval and the three return costs."""
assert 0x10000 < 0x40000 <= 0x58000
for row, exit_cost in zip((718329201, 695328043, 671974160), (6850, 7388, 6705)):
    assert 54 <= exit_cost <= 3082492
    cost = row-3082492+exit_cost
    assert cost <= row
    if row == 718329201:
        assert cost == 715253559 and 3075642+cost == row
    print(row, cost, row-cost)
