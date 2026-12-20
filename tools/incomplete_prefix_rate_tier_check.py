"""Check the fee alphabet for every admissible stop age and displacement."""
count = 0
for t in range(1,45):
    c = (t-1)%4
    j = t-1-c
    for r in range(1,t+1):
        base = 1 if r<=j-12 or r<=j-8 and c>=2 else 2
        for d in range(-4,5):
            fee = base*(1 if abs(d)==1 else 2 if abs(d)==2 else 4)
            assert fee in (1,2,4,8)
            count += 1
print(count, "fee alphabet checks")
