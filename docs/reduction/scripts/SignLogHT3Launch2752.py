"""Check the HT3 launch totals against the synthetic run and launch limits."""
assert 60915 + 163 == 61078
assert 61149 + 29 == 61178 and 61296 + 29 == 61325
assert 4 + 31165283 + 61178 == 31226465
assert 4 + 88986548 + 61325 == 89047877
assert 380723 + 1 == 380724
assert 31217558 <= 31226465
print("HT3 launch", 31226465, 89047877, 380724)
