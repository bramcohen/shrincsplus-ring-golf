import Uniform2754HighSourceOrderedEventBlockCls
import Uniform2754HighSourceOrderedEventWitnessUnion
import Uniform2754HighSourceOrderedEventPattern
import Uniform2754HighSourceCensusRate

/-! At a fixed date distinct visited sites cannot be supplied by the same helper. Restrict the witness set to the outside parents of the selected closed children. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
theorem visits (k : Fin 3) {q : ℕ} (H : Fin q → Ticket → Prop) (t : ℕ)
    (Z A : Finset Site) (r : ℕ → ℚ) (hr : 0 ≤ r t)
    (hone : ∀ i, ∀ v ∈ outPar Z A, probability (fun y => H i y ∧ heldBy k y (.vis t v)) ≤
      probability (H i) * r t) :
    probability (fun b : Bucket q => history H b ∧
      ∀ v : ↥(outPar Z A), ∃ i, heldBy k (b i) (.vis t v.val)) ≤
        probability (history H) * ((q : ℚ) * r t) ^ (outPar Z A).card := by
  have h := witness_union H (fun (v : ↥(outPar Z A)) y => heldBy k y (.vis t v.val))
    (fun _ => r t) (by
      intro i S
      apply leaf_of_unique (H i) _ (fun _ => t) r t hr S (fun _ _ => rfl)
      · intro y v _ w _ hv hw
        apply Subtype.ext
        change (Event.path k y).site t = v.val at hv
        change (Event.path k y).site t = w.val at hw
        exact hv.symm.trans hw
      · exact fun v _ => hone i v.val v.property)
  simpa only [prod_const,card_univ,Fintype.card_coe] using h

theorem fresh (k : Fin 3) (t : ℕ) (ht : t ≤ 46) (s : Site) :
    probability (fun y : Ticket => True ∧ heldBy k y (.vis t s)) ≤
    probability (fun _ : Ticket => True) * rateWide k t := by
  rw [prob_true (default : Ticket),one_mul]
  simpa [heldBy] using aliasWide k ht {s}

#print axioms visits
#print axioms fresh
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
