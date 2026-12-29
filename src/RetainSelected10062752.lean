import RetainIndexed10062752

namespace RetainPacked2752.Selection
open RetainBatch2752
set_option maxHeartbeats 30000000
set_option maxRecDepth 48000

def selected100_0 : Batch Key := [
  ((0,0,1,0),48251136),
  ((0,0,3,0),31637632),
  ((0,0,5,0),31662080),
  ((0,0,7,0),4944384),
  ((0,0,9,0),159826432),
  ((0,0,11,0),73164032),
  ((0,0,13,0),465980928),
  ((0,1,1,0),21762304),
  ((0,1,3,0),26598144),
  ((0,1,5,0),26661760),
  ((0,1,7,0),4944384),
  ((0,1,9,0),26488832),
  ((0,1,11,0),5039488),
  ((0,1,13,0),5000320),
  ((1,0,2,0),48516096),
  ((1,0,6,0),31411584),
  ((1,0,10,0),159855360),
  ((1,0,14,0),2138137600),
  ((1,1,2,0),21793792),
  ((1,1,6,0),26431488),
  ((1,1,10,0),26722304),
  ((1,1,14,0),4980096),
  ((2,0,4,0),48467200),
  ((2,0,12,0),603087872),
  ((2,1,4,0),21884160),
  ((2,1,12,0),26583040),
  ((3,0,8,0),141688576),
  ((3,1,8,0),21658368)
]

theorem selected100_0_eq :
    entries 16 6 1 0 0 false false = selected100_0 := by
  rw [← Projected.Indexed.entries_eq Projected.Indexed.b100]
  decide +kernel

def selected100_1 : Batch Key := [
]

theorem selected100_1_eq :
    entries 16 6 1 0 0 true false = selected100_1 := by
  rw [← Projected.Indexed.entries_eq Projected.Indexed.b100]
  decide +kernel

def selected100_2 : Batch Key := [
]

theorem selected100_2_eq :
    entries 16 6 1 0 0 false true = selected100_2 := by
  rw [← Projected.Indexed.entries_eq Projected.Indexed.b100]
  decide +kernel

end RetainPacked2752.Selection
