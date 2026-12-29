import RetainIndexed00062752

namespace RetainPacked2752.Selection
open RetainBatch2752
set_option maxHeartbeats 30000000
set_option maxRecDepth 48000

def selected000_0 : Batch Key := [
  ((0,0,15,0),184960)
]

theorem selected000_0_eq :
    entries 16 6 0 0 0 false false = selected000_0 := by
  rw [← Projected.Indexed.entries_eq Projected.Indexed.b000]
  decide +kernel

def selected000_1 : Batch Key := [
]

theorem selected000_1_eq :
    entries 16 6 0 0 0 true false = selected000_1 := by
  rw [← Projected.Indexed.entries_eq Projected.Indexed.b000]
  decide +kernel

def selected000_2 : Batch Key := [
]

theorem selected000_2_eq :
    entries 16 6 0 0 0 false true = selected000_2 := by
  rw [← Projected.Indexed.entries_eq Projected.Indexed.b000]
  decide +kernel

end RetainPacked2752.Selection
