from rates import *
@cache
def capital(block,d):
 out=[0,0]
 for j in range(d+1):
    den,tab=kernel(block,0,j,d-j)
    assert den==8*16**d
    for (i,o,t),coeff in tab.items():out[i]+=sum(coeff)
 return out
