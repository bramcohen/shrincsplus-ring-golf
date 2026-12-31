import SourceAxisOrder2752
import Uniform2754ChainRimBook

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Peak2752
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired PhysicalRanks
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000

/-! SourceLean2752.md, Minimality of upwards for a signed ratio. -/

theorem least_upwards {z : ℤ} {d unit a : ℕ} {x : ℚ}
    (hz : (z : ℚ) = d * x) (hd : 0 < d) (hu : 0 < unit)
    (ha : x ≤ a / (unit : ℚ)) : upwards z d unit ≤ a := by
  have bound : z.toNat * unit ≤ a * d := by
    by_cases neg : z < 0
    · rw [show z.toNat = 0 by omega, zero_mul]
      exact Nat.zero_le _
    have h : (z.toNat : ℚ) * unit ≤ (a : ℚ) * d := by
      rw [show (z.toNat : ℚ) = (z : ℚ) by exact_mod_cast (show (z.toNat : ℤ) = z by omega),
        hz, mul_assoc, mul_comm (a : ℚ)]
      exact mul_le_mul_of_nonneg_left ((le_div_iff₀ (by positivity : (0:ℚ) < unit)).mp ha)
        (by positivity)
    exact_mod_cast h
  rw [upwards, ← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hd, Nat.succ_mul]
  omega

theorem last_le {a : Catalogue} {u : ℕ} {w : Fin 11}
    (A : Listed a u w 1) {unit k l t j : ℕ} (hu : 0 < unit)
    (hq : k+l+t ≤ 28) (hj : j ≤ k+l+t) (m : Fin 16) :
    finalCost a w.val unit (k+l+t) l t j m ≤
    finalCost a w.val unit (k+(l+t)) (l+t) 0 j m := by
  have h := A.exact (k:=k) (l:=l) (t:=t) (Or.inr rfl) hq rfl hj false (by simp) m
  unfold finalCost
  apply least_upwards h (unitPos _ _ _ _ (by omega)) hu
  exact (plain_le u w (masked m) k l t j hj).trans ((le_max_right _ _).trans
    (finalCost_ok A (k:=k) (l:=l+t) (t:=0) (j:=j) hu (by omega) (by omega) m))

theorem first_le {a b : Catalogue} {u : ℕ} {w : Fin 11}
    (A : Listed a u w 0) (B : Listed b u w 2) (hw : w.val < 8)
    {unit k l t j : ℕ} (hu : 0 < unit) (hq : k+l+t ≤ 28) (hj : j ≤ k+l+t)
    (short : Bool) (hs : short=true → t=0) (m : Fin 16) (z : Bool) :
    splitPrice a b short w.val unit (k+l+t) l t j m z ≤
    splitPrice a b true w.val unit (k+(l+t)) (l+t) 0 j m z := by
  have ha := A.exact (k:=k) (l:=l) (t:=t) (Or.inl ⟨hw,Or.inl rfl⟩) hq rfl hj short hs m
  have hb := B.exact (k:=k) (l:=l) (t:=t) (Or.inl ⟨hw,Or.inr rfl⟩) hq rfl hj short hs m
  unfold splitPrice
  refine least_upwards (x:=splitTag u w (masked m) k l t j z) ?_ ?_ hu ?_
  · cases z
    · exact ha
    simp only [lane, laneScale, splitTag, if_true, Int.cast_sub, ha, hb, Nat.cast_mul,
      Nat.cast_ofNat]
    ring
  · have h := unitPos w.val (k+l+t) l t (by omega)
    cases z <;> simp [laneScale,h]
  · exact (split_le u w (masked m) k l t j hj z).trans ((le_max_right _ _).trans
      (splitPrice_ok A B hw (k:=k) (l:=l+t) (t:=0) (j:=j) hu (by omega) (by omega)
        true (fun _ => rfl) m z))

#print axioms least_upwards
#print axioms last_le
#print axioms first_le
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Peak2752
