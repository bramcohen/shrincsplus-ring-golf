import RetainIndexed00162752

namespace RetainPacked2752.Selection
open RetainBatch2752
set_option maxHeartbeats 30000000
set_option maxRecDepth 48000

def selected001_0 : Batch Key := [
  ((0,0,7,0),8827128832),
  ((0,0,11,0),6688786432),
  ((0,0,15,0),3727323136),
  ((0,1,7,0),1206358016),
  ((0,1,15,0),5208054784)
]

theorem selected001_0_eq :
    entries 16 6 0 0 1 false false = selected001_0 := by
  rw [← Projected.Indexed.entries_eq Projected.Indexed.b001]
  decide +kernel

def selected001_1 : Batch Key := [
]

theorem selected001_1_eq :
    entries 16 6 0 0 1 true false = selected001_1 := by
  rw [← Projected.Indexed.entries_eq Projected.Indexed.b001]
  decide +kernel

def selected001_2 : Batch Key := [
]

theorem selected001_2_eq :
    entries 16 6 0 0 1 false true = selected001_2 := by
  rw [← Projected.Indexed.entries_eq Projected.Indexed.b001]
  decide +kernel

end RetainPacked2752.Selection
