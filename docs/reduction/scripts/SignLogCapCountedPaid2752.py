"""Check that paid rows have room for each counted handoff."""
for limit, initial, exit_cost in [(718329201, 3075642, 6850),
                                  (695328043, 0, 7388),
                                  (671974160, 0, 6705)]:
    result = initial + (limit - 3082492) + exit_cost
    assert result <= limit and exit_cost >= 54
    print(limit, 'remaining', limit-result)
