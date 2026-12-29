import RetainIndexed01062752

namespace RetainPacked2752.Selection
open RetainBatch2752
set_option maxHeartbeats 30000000
set_option maxRecDepth 48000

def selected010_0 : Batch Key := [
  ((0,0,1,0),141256448),
  ((0,0,3,0),763435264),
  ((0,0,5,0),160258560),
  ((0,0,7,0),538652928),
  ((0,0,9,0),603030016),
  ((0,0,11,0),2604176384),
  ((0,0,13,0),8826532864),
  ((0,0,15,0),3728078848),
  ((0,1,1,0),44962048),
  ((0,1,3,0),380275712),
  ((0,1,5,0),97091840),
  ((0,1,7,0),382438912),
  ((0,1,9,0),96294400),
  ((0,1,11,0),383159552),
  ((0,1,13,0),63166720),
  ((0,1,15,0),156214016),
  ((1,0,14,0),6688626688)
]

theorem selected010_0_eq :
    entries 16 6 0 1 0 false false = selected010_0 := by
  rw [← Projected.Indexed.entries_eq Projected.Indexed.b010]
  decide +kernel

def selected010_1 : Batch Key := [
]

theorem selected010_1_eq :
    entries 16 6 0 1 0 true false = selected010_1 := by
  rw [← Projected.Indexed.entries_eq Projected.Indexed.b010]
  decide +kernel

def selected010_2 : Batch Key := [
]

theorem selected010_2_eq :
    entries 16 6 0 1 0 false true = selected010_2 := by
  rw [← Projected.Indexed.entries_eq Projected.Indexed.b010]
  decide +kernel

end RetainPacked2752.Selection
