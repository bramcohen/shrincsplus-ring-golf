"""Compare the count of terminal repair routes with the stored coefficient."""
from functools import cache

def rho(n):
    if n<=6:
        return [0,1,1,3,8,27,84][n]
    return 4**n*280000//1048576

for h in range(1,9):
    @cache
    def ways(n,l,r):
        if n==0:
            return int(r==2**h)
        count=0
        for i in range(h):
            d=2**(h-i-1)
            x=(r+d)//(2*d)
            left=max(0,(2*x-1)*d)
            right=min(2**h,(2*x+1)*d)
            if l<left<=r<right:
                count+=ways(n-1,r,right)
        return count
    for n in range(1,29):
        actual=(n==1)+ways(n,-1,0)
        assert actual<=rho(n),(h,n,actual,rho(n))
print("224 route count bounds")
