"""Each entry, visit, and send has one specified alternate parent and one bit."""
for q in range(256):
    for c in range(2):
        for x in (q+1024,q+1025):
            for b in range(2):
                actual=(2*x+b)%2049
                sibling=2*q+1-c
                sends=(2*x+1-b)%2049==sibling
                if actual==2*q+c:
                    assert x==q+1024+c and b!=c
                elif actual==sibling:
                    assert x==q+1025-c and b==c
                elif sends:
                    assert x==q+1025-c and b!=c
print("2048 activation cases")
