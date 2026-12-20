"""Check every admissible minimum age when either side comparison is used."""
count = 0
for t in range(2,29):
    for k in range(3):
        min_age = min(5,max(0,11-(k+4+t)))
        for m in range(min_age+1):
            for i in range(11):
                if m>i:
                    assert 16*2**(t+k+i)<2048
                if i >= min_age:
                    assert all(11+h-i > 0 for h in range(11))
                count += 1
print(count, "age checks across the two table branches")
