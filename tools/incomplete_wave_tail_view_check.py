"""Dropping the first word preserves the terminal extension and the next stem."""
for row in range(1 << 18):
    turns = format(row, "018b")
    stem = turns[:16]
    terminal = turns[8:]
    assert stem[4:] == turns[4:16]
    assert stem[4:] + terminal[8:] == turns[4:]
print(1 << 18, "suffix projections checked")
