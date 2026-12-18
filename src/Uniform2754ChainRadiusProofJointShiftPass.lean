import Uniform2754ChainRadiusProofJointShiftInvoice
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 32000

open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty
open PhysicalSum.ChainRim.Duty.LatePair
open PhysicalSum.ChainRim.Duty.LatePair.Joint


set_option exponentiation.threshold 1500000



open _root_.Short2755.Primary.RootGame.Alias29.Geometry
set_option maxHeartbeats 2600000
local notation "Term" => Fin 11 → Marked → ℚ

def singleCost (u q : ℕ) (A : PairCharges) (E : Term) : ℕ → Marked → ℚ
  | 0, s => E 7 s
  | p+1, s =>
    let b : Fin 11 := ⟨7-(p+1),by omega⟩
    pairedStep s q 26 (current u b) (A b ∅ s.base.lit)
      (fun j n t c z => singleCost u q A E p (s.step j n t c z)) + E b s

def selectTerm (j : Band) (E : Term) : Term :=
  fun b => if dueAt b = j then E b else fun _ => 0

theorem onlyOne (J : Finset Band) (E : Term) (nn : ∀ b s,0 ≤ E b s) (b : Fin 11) (s : Marked) :
    (∑ j ∈ J, selectTerm j E b s) ≤ E b s := by
  simp only [selectTerm,ite_apply,sum_ite_eq]
  split
  · exact le_rfl
  exact nn _ _

theorem singleUpper {u q : ℕ} {A : PairCharges} {D : EndCharges} (h : Accounts u q A D)
    (E : Term) (nn : ∀ b s,0 ≤ E b s)
    (J : Finset Band) (p : ℕ) {s : Marked} (hs : Sound s q) :
    (∑ i ∈ J,lossRoll u 26 q (selectTerm i E) p s) ≤ singleCost u q A E p s := by
  have sn (i : Band) (b : Fin 11) (x : Marked) : 0 ≤ selectTerm i E b x := by
    unfold selectTerm
    split
    · exact nn _ _
    exact le_rfl
  induction p generalizing s with
  | zero =>
    simp only [lossRoll,singleCost,max_eq_right (sn _ _ _)]
    exact onlyOne J E nn 7 s
  | succ p ih =>
    let b : Fin 11 := ⟨7-(p+1),by omega⟩
    let F : Band → Trace := fun i j n t c z => lossRoll u 26 q (selectTerm i E)
        p (s.step j n t c z)
    have hp (i : Band) := add_nonneg (pairPositive u 26 q b ∅ s (F i)) (sn i b s)
    change (∑ i ∈ J, max 0 (taggedEstimate u 26 q b ∅ s (F i) + selectTerm i E b s)) ≤ _
    simp only [max_eq_right (hp _),sum_add_distrib]
    rw [singleCost]
    refine add_le_add ?_ (onlyOne J E nn b s)
    refine pairMany J F _ _ hs ?_ (h.stop _ _ _) ?_
    · exact fun n t c r _ j hj z => h.safe b (by unfold b; simp; omega) ∅ _ _ _ r.1 r.fit.2.1 j hj z
    intro n t c r _ j hj z hz
    exact ⟨fun i _ => lossNN ..,fun e => ih (hs.advance r hj hz e)⟩

#print axioms singleUpper
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius

