import HeavyDigitRuns2752
import Uniform2754ChainOrderedProofNativeTerminal

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace Packed

open Reentry.Partial
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Alias29.FastEnd
set_option maxRecDepth 18000

def bare : Book :=
  let z := (evaluate 0 0 9 0 1 + 1).toNat
  .line 0 0 0 z (evaluate 0 0 9 0 z).toNat

theorem valid_bare : bare.valid := by
  have h (i : ℕ) : 0 ≤ evaluate 0 0 9 0 i := by
    rw [same4 _ _ _ _ 9 (Or.inl rfl)]
    exact Int.natCast_nonneg _
  unfold bare
  rw [Book.valid]
  exact ⟨(Int.toNat_of_nonneg (add_nonneg (h 1) zero_le_one)).symm,
    (Int.toNat_of_nonneg (h _)).symm⟩

def den40 (s : ℕ) : ℕ := 32400^s * 2025 * 1020^5

theorem den40_pos (s : ℕ) : 0 < den40 s := by unfold den40; positivity

theorem forty_nn (i r : ℕ) : 0 ≤ Coins.Forty.due i r := by
  let F : Fin i ↪ Fin (i+r) := ⟨fun x => ⟨x.val,by omega⟩,
    fun _ _ e => Fin.ext (congrArg (fun z : Fin (i+r) => z.val) e)⟩
  simpa using Fourth.Batch40.dueNN univ (univ.map F) (subset_univ _)

theorem second_eq (L : Book) (ok : L.valid) (i r : ℕ) :
    ((second L 0 i r).toNat : ℚ) = (den40 (i+r) : ℚ) * Coins.Forty.due i r := by
  have e := Census.end4Eq L ok i r
  rw [Census.end4,priceDen4] at e
  have pos : (0:ℚ) < den40 (i+r) := by exact_mod_cast den40_pos (i+r)
  have eq : (second L 0 i r : ℚ) = (den40 (i+r) : ℚ) * Coins.Forty.due i r := by
    rw [mul_comm]
    simpa only [den40,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using
      (div_eq_iff (by positivity)).mp e
  have nn : 0 ≤ second L 0 i r := by
    exact_mod_cast (show (0:ℚ) ≤ second L 0 i r by rw [eq]; exact mul_nonneg pos.le (forty_nn i r))
  rw [← eq,← Int.cast_natCast,Int.toNat_of_nonneg nn]

def num40 (L : Book) (n i r : ℕ) :=
  if i+r ≤ n+1 then (second L 0 i r).toNat * 32400^(n+1-(i+r)) else 0

theorem num40_eq (L : Book) (ok : L.valid) (n i r : ℕ) (h : i+r < n+2) :
    (num40 L n i r : ℚ) = (den40 (n+1) : ℚ) * Coins.Forty.due i r := by
  have le : i+r ≤ n+1 := by omega
  have scale : den40 (n+1) = den40 (i+r) * 32400^(n+1-(i+r)) := by
    unfold den40
    conv_lhs => rw [← Nat.add_sub_of_le le,pow_add]
    ring
  rw [num40,if_pos le,Nat.cast_mul,second_eq L ok,scale,Nat.cast_mul]
  ring

#print axioms valid_bare
#print axioms den40_pos
#print axioms forty_nn
#print axioms second_eq
#print axioms num40_eq
end Packed
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
