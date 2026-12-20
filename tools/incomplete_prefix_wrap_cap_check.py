"""Check the largest number of wraps and the capped dyadic bound."""
count = 0
for n in range(47):
    quotient, remainder = divmod(2**n, 2049)
    for residue in range(2049):
        wraps = quotient + (residue < remainder)
        assert wraps*2**min(11,n) <= 2**n
        count += 1
print(count, "wrap comparisons checked")
