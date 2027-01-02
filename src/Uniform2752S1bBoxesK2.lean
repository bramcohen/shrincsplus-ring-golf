import Mathlib.Tactic.Eval
import Uniform2752RetainedRankPacking
import Uniform2752S1bRankFlag

/-! Block-1 (`z = 1`) rank-packing boxes for width `k = 2` (`u = 64`, support `{1, 2, 3}`). -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Rank.Packed.S1b
open Finset SweepMatrix
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 1400
set_option Elab.async false

def freeFactorK2 (x : ℕ) := readFactor x 2 + readFactor x 3 + readFactor x 4

def fastSumK2 (f : Option (Fin 4)) (c m k table : ℕ) :=
  walk (2^172) (fun x => x%4096 * (readFactor x 0 ^ c *
    freeFactorK2 x ^ m * requiredFactor f x)) k table

def supportK2 : Miss := {1, 2, 3}

theorem fastSumK2_eq (f : Option (Fin 4)) (c m k table : ℕ) :
    fastSumK2 f c m k table = profilePolynomial supportK2 f c m k table := by
  have req (x : ℕ) : requiredFactor f x =
      (f.toList.map fun d => readFactor x (d.val+1)).prod := by
    cases f <;> simp [requiredFactor]
  have fr (x : ℕ) : freeFactorK2 x =
      ((positions supportK2).map fun d => readFactor x (d.val+1)).sum := by
    have p2 : positions ({1, 2, 3} : Miss) = [1, 2, 3] := by decide
    simp [freeFactorK2, supportK2, p2, add_assoc]
  simp only [fastSumK2, profilePolynomial, req, fr, atFactors]

def poly1K2 (f : Option (Fin 4)) (c m : ℕ) (D : Miss) :=
  pick D
    (fastSumK2 f c m 1 data1_0)
    (fastSumK2 f c m 7 data1_1)
    (fastSumK2 f c m 7 data1_2)
    (fastSumK2 f c m 37 data1_3)
    (fastSumK2 f c m 7 data1_4)
    (fastSumK2 f c m 43 data1_5)
    (fastSumK2 f c m 37 data1_6)
    (fastSumK2 f c m 108 data1_7)
    (fastSumK2 f c m 7 data1_8)
    (fastSumK2 f c m 43 data1_9)
    (fastSumK2 f c m 43 data1_10)
    (fastSumK2 f c m 150 data1_11)
    (fastSumK2 f c m 37 data1_12)
    (fastSumK2 f c m 150 data1_13)
    (fastSumK2 f c m 108 data1_14)
    (fastSumK2 f c m 108 data1_15)

theorem poly1K2_eq (z : Fin 11) (hz : representative z = 1) (f : Option (Fin 4))
    (c m h : ℕ) (hc : c ≤ 33) (hm : m ≤ 14) (D : Miss) :
    poly1K2 f c m D / (2^800)^h % (2^800) =
      inclusive (alphabet z) supportK2 f c m h D := by
  unfold poly1K2
  apply pick_spec D (fun d x => x / (2^800)^h % (2^800) =
    inclusive (alphabet z) supportK2 f c m h d)
  all_goals rw [fastSumK2_eq]
  · exact profile_digit z _ _ f c m h _ _ indices1_0 (by rw [hz]; exact valid1_0) hc hm
  · exact profile_digit z _ _ f c m h _ _ indices1_1 (by rw [hz]; exact valid1_1) hc hm
  · exact profile_digit z _ _ f c m h _ _ indices1_2 (by rw [hz]; exact valid1_2) hc hm
  · exact profile_digit z _ _ f c m h _ _ indices1_3 (by rw [hz]; exact valid1_3) hc hm
  · exact profile_digit z _ _ f c m h _ _ indices1_4 (by rw [hz]; exact valid1_4) hc hm
  · exact profile_digit z _ _ f c m h _ _ indices1_5 (by rw [hz]; exact valid1_5) hc hm
  · exact profile_digit z _ _ f c m h _ _ indices1_6 (by rw [hz]; exact valid1_6) hc hm
  · exact profile_digit z _ _ f c m h _ _ indices1_7 (by rw [hz]; exact valid1_7) hc hm
  · exact profile_digit z _ _ f c m h _ _ indices1_8 (by rw [hz]; exact valid1_8) hc hm
  · exact profile_digit z _ _ f c m h _ _ indices1_9 (by rw [hz]; exact valid1_9) hc hm
  · exact profile_digit z _ _ f c m h _ _ indices1_10 (by rw [hz]; exact valid1_10) hc hm
  · exact profile_digit z _ _ f c m h _ _ indices1_11 (by rw [hz]; exact valid1_11) hc hm
  · exact profile_digit z _ _ f c m h _ _ indices1_12 (by rw [hz]; exact valid1_12) hc hm
  · exact profile_digit z _ _ f c m h _ _ indices1_13 (by rw [hz]; exact valid1_13) hc hm
  · exact profile_digit z _ _ f c m h _ _ indices1_14 (by rw [hz]; exact valid1_14) hc hm
  · exact profile_digit z _ _ f c m h _ _ indices1_15 (by rw [hz]; exact valid1_15) hc hm

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 100000 in
def leavesK2_none : List Nat := eval% (List.range 285).map (Uniform2752S1bRankFlag.table1W 2 none)
def tK2_none (i : Nat) := leavesK2_none.getD (min i 284) 0

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 100000 in
def leavesK2_1 : List Nat := eval% (List.range 266).map (Uniform2752S1bRankFlag.table1W 2 (some 1))
def tK2_1 (i : Nat) := leavesK2_1.getD (min i 265) 0

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 100000 in
def leavesK2_2 : List Nat := eval% (List.range 266).map (Uniform2752S1bRankFlag.table1W 2 (some 2))
def tK2_2 (i : Nat) := leavesK2_2.getD (min i 265) 0

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 100000 in
def leavesK2_3 : List Nat := eval% (List.range 266).map (Uniform2752S1bRankFlag.table1W 2 (some 3))
def tK2_3 (i : Nat) := leavesK2_3.getD (min i 265) 0

def boxK2_none : LawBox := ⟨19, 13, 15, 0, tK2_none⟩
def boxK2_1 : LawBox := ⟨19, 13, 14, 1, tK2_1⟩
def boxK2_2 : LawBox := ⟨19, 13, 14, 1, tK2_2⟩
def boxK2_3 : LawBox := ⟨19, 13, 14, 1, tK2_3⟩

def rK2_none := cell poly1K2 255 13 15 none tK2_none
set_option maxHeartbeats 200000000 in
theorem checkedK2_none : segment rK2_none 0 285 = true := by
  repeat' (apply splitSegment; decide)
  all_goals decide +kernel

def rK2_1 := cell poly1K2 255 13 14 (some 1) tK2_1
set_option maxHeartbeats 200000000 in
theorem checkedK2_1 : segment rK2_1 0 266 = true := by
  repeat' (apply splitSegment; decide)
  all_goals decide +kernel

def rK2_2 := cell poly1K2 255 13 14 (some 2) tK2_2
set_option maxHeartbeats 200000000 in
theorem checkedK2_2 : segment rK2_2 0 266 = true := by
  repeat' (apply splitSegment; decide)
  all_goals decide +kernel

def rK2_3 := cell poly1K2 255 13 14 (some 3) tK2_3
set_option maxHeartbeats 200000000 in
theorem checkedK2_3 : segment rK2_3 0 266 = true := by
  repeat' (apply splitSegment; decide)
  all_goals decide +kernel

theorem boxK2_none_valid (z : Fin 11) (hz : representative z = 1) :
    boxK2_none.Valid z supportK2 none := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  intro c h m i hc hh hm hi'
  have ml : m < 15 := hm
  exact cell_bound z supportK2 none poly1K2 255 13 15 19 tK2_none
    (radix1 z hz) (poly1K2_eq z hz none) checkedK2_none c h m i hc hh hm (by omega) hi'

theorem boxK2_1_valid (z : Fin 11) (hz : representative z = 1) :
    boxK2_1.Valid z supportK2 (some 1) := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  intro c h m i hc hh hm hi'
  have ml : m < 14 := hm
  exact cell_bound z supportK2 (some 1) poly1K2 255 13 14 19 tK2_1
    (radix1 z hz) (poly1K2_eq z hz (some 1)) checkedK2_1 c h m i hc hh hm (by omega) hi'

theorem boxK2_2_valid (z : Fin 11) (hz : representative z = 1) :
    boxK2_2.Valid z supportK2 (some 2) := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  intro c h m i hc hh hm hi'
  have ml : m < 14 := hm
  exact cell_bound z supportK2 (some 2) poly1K2 255 13 14 19 tK2_2
    (radix1 z hz) (poly1K2_eq z hz (some 2)) checkedK2_2 c h m i hc hh hm (by omega) hi'

theorem boxK2_3_valid (z : Fin 11) (hz : representative z = 1) :
    boxK2_3.Valid z supportK2 (some 3) := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  intro c h m i hc hh hm hi'
  have ml : m < 14 := hm
  exact cell_bound z supportK2 (some 3) poly1K2 255 13 14 19 tK2_3
    (radix1 z hz) (poly1K2_eq z hz (some 3)) checkedK2_3 c h m i hc hh hm (by omega) hi'

#print axioms boxK2_none_valid
#print axioms boxK2_1_valid
#print axioms boxK2_2_valid
#print axioms boxK2_3_valid
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Rank.Packed.S1b
