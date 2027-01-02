import Mathlib.Tactic.Eval
import Uniform2752RetainedRankPacking
import Uniform2752S1bRankFlag

/-! Block-1 (`z = 1`) rank-packing boxes for width `k = 0` (`u = 16`, support `{3}`). -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Rank.Packed.S1b
open Finset SweepMatrix
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 1400
set_option Elab.async false

def freeFactorK0 (x : ℕ) := readFactor x 4

def fastSumK0 (f : Option (Fin 4)) (c m k table : ℕ) :=
  walk (2^172) (fun x => x%4096 * (readFactor x 0 ^ c *
    freeFactorK0 x ^ m * requiredFactor f x)) k table

def supportK0 : Miss := {3}

theorem fastSumK0_eq (f : Option (Fin 4)) (c m k table : ℕ) :
    fastSumK0 f c m k table = profilePolynomial supportK0 f c m k table := by
  have req (x : ℕ) : requiredFactor f x =
      (f.toList.map fun d => readFactor x (d.val+1)).prod := by
    cases f <;> simp [requiredFactor]
  have fr (x : ℕ) : freeFactorK0 x =
      ((positions supportK0).map fun d => readFactor x (d.val+1)).sum := by
    have p0 : positions ({3} : Miss) = [3] := by decide
    simp [freeFactorK0, supportK0, p0]
  simp only [fastSumK0, profilePolynomial, req, fr, atFactors]

def poly1K0 (f : Option (Fin 4)) (c m : ℕ) (D : Miss) :=
  pick D
    (fastSumK0 f c m 1 data1_0)
    (fastSumK0 f c m 7 data1_1)
    (fastSumK0 f c m 7 data1_2)
    (fastSumK0 f c m 37 data1_3)
    (fastSumK0 f c m 7 data1_4)
    (fastSumK0 f c m 43 data1_5)
    (fastSumK0 f c m 37 data1_6)
    (fastSumK0 f c m 108 data1_7)
    (fastSumK0 f c m 7 data1_8)
    (fastSumK0 f c m 43 data1_9)
    (fastSumK0 f c m 43 data1_10)
    (fastSumK0 f c m 150 data1_11)
    (fastSumK0 f c m 37 data1_12)
    (fastSumK0 f c m 150 data1_13)
    (fastSumK0 f c m 108 data1_14)
    (fastSumK0 f c m 108 data1_15)

theorem poly1K0_eq (z : Fin 11) (hz : representative z = 1) (f : Option (Fin 4))
    (c m h : ℕ) (hc : c ≤ 33) (hm : m ≤ 14) (D : Miss) :
    poly1K0 f c m D / (2^800)^h % (2^800) =
      inclusive (alphabet z) supportK0 f c m h D := by
  unfold poly1K0
  apply pick_spec D (fun d x => x / (2^800)^h % (2^800) =
    inclusive (alphabet z) supportK0 f c m h d)
  all_goals rw [fastSumK0_eq]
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
def leavesK0_none : List Nat := eval% (List.range 285).map (Uniform2752S1bRankFlag.table1W 0 none)
def tK0_none (i : Nat) := leavesK0_none.getD (min i 284) 0

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 100000 in
def leavesK0_3 : List Nat := eval% (List.range 266).map (Uniform2752S1bRankFlag.table1W 0 (some 3))
def tK0_3 (i : Nat) := leavesK0_3.getD (min i 265) 0

def boxK0_none : LawBox := ⟨19, 13, 15, 0, tK0_none⟩
def boxK0_3 : LawBox := ⟨19, 13, 14, 1, tK0_3⟩

def rK0_none := cell poly1K0 255 13 15 none tK0_none
set_option maxHeartbeats 200000000 in
theorem checkedK0_none : segment rK0_none 0 285 = true := by
  repeat' (apply splitSegment; decide)
  all_goals decide +kernel

def rK0_3 := cell poly1K0 255 13 14 (some 3) tK0_3
set_option maxHeartbeats 200000000 in
theorem checkedK0_3 : segment rK0_3 0 266 = true := by
  repeat' (apply splitSegment; decide)
  all_goals decide +kernel

theorem boxK0_none_valid (z : Fin 11) (hz : representative z = 1) :
    boxK0_none.Valid z supportK0 none := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  intro c h m i hc hh hm hi'
  have ml : m < 15 := hm
  exact cell_bound z supportK0 none poly1K0 255 13 15 19 tK0_none
    (radix1 z hz) (poly1K0_eq z hz none) checkedK0_none c h m i hc hh hm (by omega) hi'

theorem boxK0_3_valid (z : Fin 11) (hz : representative z = 1) :
    boxK0_3.Valid z supportK0 (some 3) := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  intro c h m i hc hh hm hi'
  have ml : m < 14 := hm
  exact cell_bound z supportK0 (some 3) poly1K0 255 13 14 19 tK0_3
    (radix1 z hz) (poly1K0_eq z hz (some 3)) checkedK0_3 c h m i hc hh hm (by omega) hi'

#print axioms boxK0_none_valid
#print axioms boxK0_3_valid
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Rank.Packed.S1b
