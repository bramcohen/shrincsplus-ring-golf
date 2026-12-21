from itertools import product
for n in range(5):
 for c in product([False,True],repeat=n+1):
  for a in product(range(4),repeat=n): # off, direct, pair parent, direct
   seen=keep=True
   pending=False
   for t in range(n+1):
    direct=t<n and a[t] in (1,3)
    live=seen and c[t]
    erased=direct and not (live or pending)
    seen=live or pending or direct
    keep=keep and c[t] or pending or erased
    assert seen==keep
    pending=t<n and a[t]==2
print('erasure OK')
