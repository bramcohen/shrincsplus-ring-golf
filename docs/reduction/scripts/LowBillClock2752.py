"""Apply each section-six substitution once, in CPU microseconds."""

assert __debug__
prior=(2694082932,3877465150-852970000,6000000000,6083530000-804840000)
def work(lanes,rate,read,quarters):
    g4=prior[0]-427659394-1208416320+2*(rate*9460176+10*915768)
    g5=prior[1]-605111500
    gd=prior[2]+100000000-(2*1853930000*quarters*3//16)
    rows,live=(14597528,351170486) if lanes==56 else (27074244,493432642)
    ga=400000000+2*(10*rows+read*live)
    return g4,g5,gd,ga

print('baseline',prior,sum(prior))
for lanes in (56,60):
    parent=prior[:3]+(prior[3] if lanes==56 else 8127552000,)
    for rates in [(45,3,2),(60,5,1),(30,2,3)]:
        new=work(lanes,*rates)
        print(lanes,rates,new,sum(new),sum(parent)-sum(new),sum(prior)-sum(new))
print('bytes',26000+22000+16000+35000+140000)
