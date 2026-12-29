import RetainIndexed01162752

namespace RetainPacked2752.Selection
open RetainBatch2752
set_option maxHeartbeats 30000000
set_option maxRecDepth 48000

def selected011_0 : Batch Key := [
  ((0,0,1,0),47684447500288),
  ((0,0,3,0),221353391876096),
  ((0,0,5,0),458572761079808),
  ((0,0,7,0),277501147408384),
  ((0,0,9,0),379318950543360),
  ((0,0,11,0),341328516423680),
  ((0,0,13,0),238381616103424),
  ((0,0,15,0),126480400056320),
  ((0,1,1,0),20089000734720),
  ((0,1,3,0),111585104719872),
  ((0,1,5,0),71584235585536),
  ((0,1,7,0),80717610438656),
  ((0,1,9,0),25361180995584),
  ((0,1,11,0),101540765503488),
  ((0,1,13,0),251808985272320),
  ((0,1,15,0),106384804777984),
  ((0,2,1,0),1898108129280),
  ((0,2,3,0),14702580332544),
  ((0,2,5,0),3647422322688),
  ((0,2,7,0),13981592629248),
  ((0,2,9,0),3000665487360),
  ((0,2,11,0),11773354622976),
  ((0,2,13,0),1910344538112),
  ((0,2,15,0),4698890913792),
  ((1,0,6,0),344728016011264),
  ((1,0,10,0),267423732695040),
  ((1,0,14,0),195280104718336),
  ((1,1,6,0),42137109282816),
  ((1,1,14,0),189824464257024)
]

theorem selected011_0_eq :
    entries 16 6 0 1 1 false false = selected011_0 := by
  rw [← Projected.Indexed.entries_eq Projected.Indexed.b011]
  decide +kernel

def selected011_1 : Batch Key := [
]

theorem selected011_1_eq :
    entries 16 6 0 1 1 true false = selected011_1 := by
  rw [← Projected.Indexed.entries_eq Projected.Indexed.b011]
  decide +kernel

def selected011_2 : Batch Key := [
]

theorem selected011_2_eq :
    entries 16 6 0 1 1 false true = selected011_2 := by
  rw [← Projected.Indexed.entries_eq Projected.Indexed.b011]
  decide +kernel

end RetainPacked2752.Selection
