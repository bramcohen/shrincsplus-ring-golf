"""No trajectory at the two end cuts can enter two first-contact bands."""
count=0
for cut in (36,40):
    for i in range(46-cut):
        for x in ([0] if not i else [])+list(range(1024,1025+2**i)):
            for j in range(i+1,46-cut):
                for d in range(2**(j-i)):
                    y=(x*2**(j-i)+d)%2049
                    assert not 1024<=y<=1024+2**j
                    count+=1
print(count,"band separations")
