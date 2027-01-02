import Alias29ContactsPairGatherQuad20
import Alias29ContactsPairGatherQuad21
import Alias29ContactsPairGatherQuad22
import Alias29ContactsPairGatherQuad23
import Alias29ContactsPairGatherQuad24
import Alias29ContactsPairGatherQuad25
import Alias29ContactsPairGatherQuad26
namespace Alias29.PairLite
set_option maxHeartbeats 1000000
def shelf20 := sh7 packet200 packet201 packet202 packet203 packet204 packet205 packet206
theorem shelf20_ok (l : Nat) (hl : l ≤ 6) (i o : Bool) :
    agrees 32 1 0 l i o (shelf20 l i o) :=
  sh7_ok packet200_ok packet201_ok packet202_ok packet203_ok packet204_ok packet205_ok packet206_ok l hl i o
def shelf21 := sh6 packet210 packet211 packet212 packet213 packet214 packet215
theorem shelf21_ok (l : Nat) (hl : l ≤ 5) (i o : Bool) :
    agrees 32 1 1 l i o (shelf21 l i o) :=
  sh6_ok packet210_ok packet211_ok packet212_ok packet213_ok packet214_ok packet215_ok l hl i o
def shelf22 := sh5 packet220 packet221 packet222 packet223 packet224
theorem shelf22_ok (l : Nat) (hl : l ≤ 4) (i o : Bool) :
    agrees 32 1 2 l i o (shelf22 l i o) :=
  sh5_ok packet220_ok packet221_ok packet222_ok packet223_ok packet224_ok l hl i o
def shelf23 := sh4 packet230 packet231 packet232 packet233
theorem shelf23_ok (l : Nat) (hl : l ≤ 3) (i o : Bool) :
    agrees 32 1 3 l i o (shelf23 l i o) :=
  sh4_ok packet230_ok packet231_ok packet232_ok packet233_ok l hl i o
def shelf24 := sh3 packet240 packet241 packet242
theorem shelf24_ok (l : Nat) (hl : l ≤ 2) (i o : Bool) :
    agrees 32 1 4 l i o (shelf24 l i o) :=
  sh3_ok packet240_ok packet241_ok packet242_ok l hl i o
def shelf25 := sh2 packet250 packet251
theorem shelf25_ok (l : Nat) (hl : l ≤ 1) (i o : Bool) :
    agrees 32 1 5 l i o (shelf25 l i o) :=
  sh2_ok packet250_ok packet251_ok l hl i o
def shelf26 := sh1 packet260
theorem shelf26_ok (l : Nat) (hl : l ≤ 0) (i o : Bool) :
    agrees 32 1 6 l i o (shelf26 l i o) :=
  sh1_ok packet260_ok l hl i o
def block2 := blk7 shelf20 shelf21 shelf22 shelf23 shelf24 shelf25 shelf26
theorem block2_ok (e l : Nat) (h : e + l ≤ 6) (i o : Bool) :
    agrees 32 1 e l i o (block2 e l i o) :=
  blk7_ok shelf20_ok shelf21_ok shelf22_ok shelf23_ok shelf24_ok shelf25_ok shelf26_ok e l h i o
end Alias29.PairLite
