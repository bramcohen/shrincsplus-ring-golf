"""Check that the counted rows use the same search and launch allowances."""
rows = [(2100738, 718329201, 1530327, 664545366, 6850),
        (2210764, 695328043, 1293081, 600436712, 7388),
        (1866859, 671974160, 1296448, 618190368, 6705)]
for i, (blocks, cycles, search, ordinary, exit_cycles) in enumerate(rows):
    residual = cycles - 3082492 - ordinary - 4
    assert residual >= 0 and blocks >= search
    entry = 3075642 if i == 0 else 0
    assert entry + 4 + residual + ordinary + exit_cycles <= cycles
    print(f'HT{2-i} builder {blocks-search} blocks, {residual} ordinary')
