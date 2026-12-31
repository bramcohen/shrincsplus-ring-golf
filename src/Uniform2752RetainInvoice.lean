import Uniform2752RetainMajorant
import JoinedAgeGateEq
import Uniform2754ChainRadiusProofJointShiftWideMenu

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxRecDepth 32000

open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty
open PhysicalSum.ChainRim.Duty.LatePair
open PhysicalSum.ChainRim.Duty.LatePair.Joint

set_option exponentiation.threshold 1500000

open PhysicalSum.ChainRim
open _root_.Uniform2752.RetainMajorant
set_option autoImplicit false
set_option maxHeartbeats 2200000

def installedWindow (w : Uniform2752.RetainMajorant.Window) : Paired.Window :=
  ⟨w.k,w.x,w.y,w.z,w.tx,w.ty,w.tz⟩

def growsTag (s t : ℕ) :=
  Paired.budget (Paired.Duty.eraseThree s) ≤
    Paired.budget (Paired.Duty.eraseThree t) ∧ t ≠ 3

def countsTags (w : Paired.Window) (x y z : ℕ) : Paired.Window :=
  ⟨w.k,w.x,w.y,w.z,x,y,z⟩

theorem permits_more (w : Paired.Window) (x y z : ℕ)
    (hx : growsTag w.tx x) (hy : growsTag w.ty y) (hz : growsTag w.tz z)
    (c : Code) (h : permitted w c) : permitted (countsTags w x y z) c := by
  have g : growsTag (tagAt w (tier c)) (tagAt (countsTags w x y z) (tier c)) := by
    unfold tagAt
    split
    · exact hx
    · split
      · exact hy
      · exact hz
  exact ⟨h.1.trans (Nat.mul_le_mul_left _ g.1), fun ht => (g.2 ht).elim⟩

theorem invoice_more (C R : ℕ) (i : Fin 3) (q : ℕ) (d : Fin 4) (inc fst : Bool)
    (w : Paired.Window) (x y z : ℕ)
    (hx : growsTag w.tx x) (hy : growsTag w.ty y) (hz : growsTag w.tz z)
    (hw : ∀ j, JoinedAge.Gate.word (den (Event.width i) 7) (num (Event.width i) 7)
      q w.k w.x w.y w.z w.ty w.tz j ≤
      JoinedAge.Gate.word (den (Event.width i) 7) (num (Event.width i) 7)
      q w.k w.x w.y w.z y z j) :
    WideFinal.invoice C R i q d inc fst w ≤
      WideFinal.invoice C R i q d inc fst (countsTags w x y z) := by
  let v := countsTags w x y z
  have flags (E L : ℕ) (a : Flags) (ha : billFlag q d w E L a) :
      billFlag q d v E L a := by
    obtain ⟨⟨p, r, s, t, a0, a1, a2, a3, a4, a5⟩, cap⟩ := ha
    have lift := permits_more w x y z hx hy hz
    exact ⟨⟨p, r, s, t, fun h => lift _ (a0 h), fun h => lift _ (a1 h),
      fun h => lift _ (a2 h), fun h => lift _ (a3 h), fun h => lift _ (a4 h),
      fun h => lift _ (a5 h)⟩, cap⟩
  unfold WideFinal.invoice
  refine sum_le_sum fun j _ => Nat.mul_le_mul ?_ ?_
  · have hm := hw j
    change JoinedAge.Gate.word (den (Event.width i) 7) (num (Event.width i) 7)
      q w.k w.x w.y w.z w.ty w.tz j ≤
      JoinedAge.Gate.word (den (Event.width i) 7) (num (Event.width i) 7)
      q v.k v.x v.y v.z v.ty v.tz j at hm
    rw [JoinedAge.Gate.word_eq w, JoinedAge.Gate.word_eq v] at hm
    simp only [rowWeight, countsTags]
    split
    · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hm)
    · exact le_rfl
  · unfold WideFinal.tariff
    refine Finset.sup_le fun a ha => ?_
    have ok := flags (j%(q+1)) (j/(q+1)) a (mem_filter.mp ha).2
    exact Finset.le_sup (f := WideFinal.entry C R i q d inc fst v (j%(q+1)) (j/(q+1)))
      (mem_filter.mpr ⟨mem_univ a, ok⟩)

def terminalFee (C R : ℕ) (i : Fin 3) (q : ℕ) (d : Fin 4) (fst : Bool)
    (hb : ℕ) (w : Uniform2752.RetainMajorant.Window) :=
  WideFinal.invoice C R i q d (decide (hb = 1)) fst (installedWindow w)

theorem fee_bit (C R : ℕ) (i : Fin 3) (q : ℕ) (d : Fin 4) (fst : Bool)
    (hb : ℕ) (_ : hb < 2) (w : Uniform2752.RetainMajorant.Window) (hw : ValidTags w) :
    terminalFee C R i q d fst hb w ≤ terminalFee C R i q d fst hb (bitLift w) := by
  exact invoice_more C R i q d (decide (hb = 1)) fst (installedWindow w)
    (bitTag w.x w.tx) (bitTag w.y w.ty) (bitTag w.z w.tz)
    (budget_eraseThree_le_bitTag w.x w.tx hw.1)
    (budget_eraseThree_le_bitTag w.y w.ty hw.2.1)
    (budget_eraseThree_le_bitTag w.z w.tz hw.2.2.1)
    (joinedWord_le_bitLift hw _ _ q)

theorem fee_all (C R : ℕ) (i : Fin 3) (q : ℕ) (d : Fin 4) (fst : Bool)
    (hb : ℕ) (hh : hb < 2) (w : Uniform2752.RetainMajorant.Window) (hw : ValidTags w) :
    terminalFee C R i q d fst hb w ≤ terminalFee C R i q d fst hb (taglessLift w) := by
  refine (fee_bit C R i q d fst hb hh w hw).trans ?_
  exact invoice_more C R i q d (decide (hb = 1)) fst (installedWindow (bitLift w))
    (maxTag w.x) (maxTag w.y) (maxTag w.z)
    (budget_eraseThree_bitTag_le_maxTag w.x w.tx)
    (budget_eraseThree_bitTag_le_maxTag w.y w.ty)
    (budget_eraseThree_bitTag_le_maxTag w.z w.tz)
    (joinedWord_bitLift_le_tagless w _ _ q)

#print axioms permits_more
#print axioms invoice_more
#print axioms fee_bit
#print axioms fee_all

end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
