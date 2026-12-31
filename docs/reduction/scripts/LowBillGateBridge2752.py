"""Rebase fixed section-six CPU scenarios, using microseconds."""
old=(2694082932,3877465150,6000000000,6083530000)
core=(old[0]-338685120-427659394,
      old[1]-852970000-605111500,
      old[2]-1290447500,3902080732)
extended=tuple(x-y for x,y in zip(core,(114573670,113704110,32696500+105393000,725164242)))
base=sum(old)
for parts,proof in [(core,239000+12000+8000),(extended,239000+12000+8000+22000+18000+90000+28000+40000)]:
    delta=base-sum(parts)
    hist=114442560000-46574514000+1198000000-delta
    after=72000000000-hist-7144630000
    print(parts,sum(parts),delta,proof+24000+12000,hist,after)
    # Coverage allowance 5854.0547575 s, conservatively drop half a microsecond.
    for pb in [29079050000,32512410000,37288860000]:
        print(pb,pb-5854054757-delta)
    print('retention ppm',-(-4210676000*1000000//delta))
