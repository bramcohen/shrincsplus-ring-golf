import RetainIndexed00362752

namespace RetainPacked2752.Selection
open RetainBatch2752
set_option maxHeartbeats 30000000
set_option maxRecDepth 48000

def selected003_0 : Batch Key := [
  ((0,0,3,0),163417936511121358848),
  ((0,0,7,0),95937269107935084544),
  ((0,0,11,0),63407741456457662464),
  ((0,0,15,0),8966128697966854144),
  ((0,1,3,0),82395616967839186944),
  ((0,1,7,0),96281146127327232000),
  ((0,1,11,0),55279996642703179776),
  ((0,1,15,0),15482932898003681280),
  ((0,2,3,0),7722939989511241728),
  ((0,2,7,0),35776731185224286208),
  ((0,2,11,0),16410918495050268672),
  ((0,2,15,0),9521077352570683392),
  ((0,3,7,0),3392630361213894656),
  ((0,3,15,0),4321999307936825344)
]

theorem selected003_0_eq :
    entries 16 6 0 0 3 false false = selected003_0 := by
  rw [← Projected.Indexed.entries_eq Projected.Indexed.b003]
  decide +kernel

def selected003_1 : Batch Key := [
]

theorem selected003_1_eq :
    entries 16 6 0 0 3 true false = selected003_1 := by
  rw [← Projected.Indexed.entries_eq Projected.Indexed.b003]
  decide +kernel

def selected003_2 : Batch Key := [
]

theorem selected003_2_eq :
    entries 16 6 0 0 3 false true = selected003_2 := by
  rw [← Projected.Indexed.entries_eq Projected.Indexed.b003]
  decide +kernel

end RetainPacked2752.Selection
