import RetainIndexed00262752

namespace RetainPacked2752.Selection
open RetainBatch2752
set_option maxHeartbeats 30000000
set_option maxRecDepth 48000

def selected002_0 : Batch Key := [
  ((0,0,3,0),689495036493824),
  ((0,0,7,0),899444968759296),
  ((0,0,11,0),633799980908544),
  ((0,0,15,0),174796467470336),
  ((0,1,3,0),84281199722496),
  ((0,1,7,0),654744879611904),
  ((0,1,11,0),379653027201024),
  ((0,1,15,0),216031908888576),
  ((0,2,7,0),73530601881600),
  ((0,2,15,0),148921234022400)
]

theorem selected002_0_eq :
    entries 16 6 0 0 2 false false = selected002_0 := by
  rw [← Projected.Indexed.entries_eq Projected.Indexed.b002]
  decide +kernel

def selected002_1 : Batch Key := [
]

theorem selected002_1_eq :
    entries 16 6 0 0 2 true false = selected002_1 := by
  rw [← Projected.Indexed.entries_eq Projected.Indexed.b002]
  decide +kernel

def selected002_2 : Batch Key := [
]

theorem selected002_2_eq :
    entries 16 6 0 0 2 false true = selected002_2 := by
  rw [← Projected.Indexed.entries_eq Projected.Indexed.b002]
  decide +kernel

end RetainPacked2752.Selection
