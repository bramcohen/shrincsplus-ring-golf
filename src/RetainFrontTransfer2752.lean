import RetainFrontPrice2752
import RetainRearScale2752
import Uniform2754ChainRimStack

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim.PackedRow.MenuDP.RearCook2752
open Finset Reentry.Partial.Flex
open Reentry.Partial.Flex.RearGeometry2752
open Reentry.Partial.Flex.Wide.History2754 (catalogue)
open Reentry.Partial.Flex.Wide.History2754.Draws (supportedAt)
open PhysicalSum.ChainRim.FrontPrice2752
open RetainRearFields2752 (entry basic weighted)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

theorem early_edge (d : Fin 4) (j : ℕ) (hj : j < 8) (b : Bool) :
    earlyUnit (RearGeometry2752.edge d j hj) b * 1024 = RetainRearFields2752.edgeFee 0 j b := by
  have h : 0 ∈ options 8 j ((half j).toNat-2) := by rw [endpoints j hj.le]; simp
  simp only [earlyUnit, RearGeometry2752.edge, key, PhysicalSum.ChainRim.FrontPrice2752.scaled, endpoint_count j hj.le, h,
    if_true, RetainRearFields2752.edgeFee, show 10+j-min 9 (11-0) = j+1 by omega]

theorem early_inner (d : Fin 4) (j : ℕ) (hj : j < 8) (b : Bool) :
    earlyUnit (inside d j hj) b * 1024 = RetainRearFields2752.innerFee 0 j b := by
  have h : 0 ∉ options 8 (j+1) ((half j).toNat-2) := by
    rw [RearGeometry2752.interior j hj]
    simp
  simp only [earlyUnit, inside, key, PhysicalSum.ChainRim.FrontPrice2752.scaled, interior_count j hj, if_neg h,
    RetainRearFields2752.innerFee, show 10+(j+1)-min 10 (11-0) = j+1 by omega]

theorem early_fee (d : Fin 4) (j : ℕ) (hj : j < 8) (b : Bool) :
    PhysicalSum.ChainRim.menu (atBand d 8 j) earlyUnit b * 1024 =
      RetainRearFields2752.basic 0 j b := by
  unfold PhysicalSum.ChainRim.menu
  rw [sumAt d 8 j le_rfl hj, add_mul, early_edge, RetainRearFields2752.basic]
  by_cases z : j = 0
  · rw [if_pos z, if_pos z, zero_mul, add_zero, add_zero]
  · rw [if_neg z, if_neg z, early_inner, Nat.cast_add]

private theorem ceilExact {z s : ℚ} {n : ℕ} (hs : 0 < s) (h : z*s = n) :
    ⌈|z| * s⌉₊ = n := by
  rw [← abs_of_pos hs, ← abs_mul, h, abs_of_nonneg (Nat.cast_nonneg n)]
  simp

private theorem ceilMax {a b s : ℚ} {m n : ℕ} (hs : 0 < s) (ha : a*s = m)
    (hb : b*s = n) (p : ℕ) :
    ⌈|max a (p*b)| * s⌉₊ = max m (p*n) := by
  apply ceilExact hs
  rw [max_mul_of_nonneg _ _ hs.le, ha, mul_assoc, hb]
  push_cast
  <;> rfl

theorem plain_push (q : ℕ) (big : Bool) (f : Bool → ℚ) (g : WarmDemand2752.Level)
    (a : f false * 1024 = g.a) (b : f true * 1024 = g.b) (c : g.c = 0) (e : g.e = 0) :
    push (advanceCost q big f) = WarmRep2752.Inc (RetainFrontFields2752.mode q big) g := by
  rw [← push_eq]
  apply congrArg push
  funext n
  let p := if big then bigReserve q else 170
  change cif (padded p f,(0,0)) = fieldsAt ⟨p,false⟩ g n
  simp only [cif, padded, fieldsAt, Bool.false_eq_true, false_and, if_false, c, e]
  rw [ceilMax (by norm_num) a b p, ceilExact (by norm_num) b]
  norm_num

theorem early_push (q : ℕ) (big : Bool) (d : Fin 4) (j : ℕ) (hj : j < 8) :
    earlyI q big (atBand d 8 j) = WarmRep2752.Inc (RetainFrontFields2752.mode q big)
      (RetainFrontFields2752.early q d.val j) := by
  rw [earlyI, if_pos (occupied d 8 j le_rfl hj)]
  exact plain_push q big _ _ (early_fee d j hj false) (early_fee d j hj true) rfl rfl

theorem first_push (q : ℕ) (big : Bool) (d : Fin 4) (j : ℕ) (hj : 0 < j) (hu : j < 8)
    (far : Bool) :
    push (advanceCost q big (firstMenu d far (key j))) =
      WarmRep2752.Inc (RetainFrontFields2752.mode q big)
        (RetainFrontFields2752.first q d.val far j) :=
  plain_push q big _ _ (first_fee d j hj hu far false) (first_fee d j hj hu far true) rfl rfl

theorem anchor_push (q : ℕ) (big : Bool) (d : Fin 4) :
    push (advanceCost q big (anchor d)) =
      WarmRep2752.Inc (RetainFrontFields2752.mode q big) RetainFrontFields2752.anchor :=
  plain_push q big _ _ (anchor_fee d false) (anchor_fee d true) rfl rfl

end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim.PackedRow.MenuDP.RearCook2752
