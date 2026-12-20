import Uniform2754HighSourceOrderedEventOrdSourceImpact

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Markers.Source
open Marker

theorem marginal (R : Schedule) {f : Value} (hf : Marker.Good f) (x : Res) (n : ℕ)
    (H : Ticket → Prop) (P A : Fin 4 → Ticket → Prop)
    (C : Fin 4 → List (Fin 4) → Ticket → ℚ) (ds : List (Fin 4))
    (hp : ∀ d ∈ ds, probability (fun s => H s ∧ P d s) ≤ probability H * (R d).resolve)
    (ha : ∀ d ∈ ds, probability (fun s => H s ∧ A d s) ≤ probability H * (R d).arrive)
    (hc : ∀ d ts, d :: ts <:+ ds →
      weight (fun s => H s ∧ A d s) (C d ts) ≤
        probability (fun s => H s ∧ A d s) * roll R f ts .companion x n) :
    weight H (fun s => impact f x n P A C s ds) ≤ probability H * premium R f x n ds := by
  induction ds with
  | nil => simp only [impact,premium,weight_const,le_refl]
  | cons d ds ih =>
    simp only [impact,premium,weight_add,weight_branch,weight_const]
    rw [mul_add,mul_add,← mul_assoc,← mul_assoc (probability H) (R d).arrive]
    refine add_le_add (add_le_add ?_ ?_) (ih (fun i hi => hp i (List.mem_cons_of_mem d hi))
      (fun i hi => ha i (List.mem_cons_of_mem d hi)) ?_)
    · exact mul_le_mul_of_nonneg_right (hp d (by simp))
        (sub_nonneg.mpr (hf.mono (pay_le d x) n))
    · exact (hc d ds ⟨[],rfl⟩).trans (mul_le_mul_of_nonneg_right
        (ha d (by simp)) ((roll_good R hf ds .companion).nn x n))
    intro i ts ht
    exact hc i ts (ht.trans (List.suffix_cons _ _))

#print axioms marginal
end Packed.Markers.Source
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
