import Uniform2754HighSourceOrderedCoverSplit
/-!
The union over witness assignments with per-slot rates (rabatelr-1, CH47).  No `sorry`.  Additive; no certified file
is changed.

`witness_union_slot` : cells `K` (a finite type), a witness relation `W kappa y`, and a rate `r i kappa` for each helper
slot `i` and cell `kappa`.  If for every slot `i` and every set `S` of cells

  P(H i and y witnesses every cell of S) <= P(H i) * prod_{kappa in S} r i kappa

then

  P(history H and every cell is witnessed by some helper) <= P(history H) * prod_kappa (sum_i r i kappa).

With `r i = r` for every slot this is `witness_union` (`sum_i r = q r`).  The per-slot form lets a slot that sits on or
next to an open node carry its companion rate (about 1/2, the c rows) while the other slots carry `2 prem frate`.

Proof: as `witness_union`.  Union over the assignments `f : K -> Fin q`; for a fixed `f` the event is the `history` of
the grouped events `H i and y witnesses f^-1(i)`, which factors by `historyProb`; regrouping the product over slots by
cells gives `prod_kappa r (f kappa) kappa`, and the sum over `f` of that product is `prod_kappa sum_i r i kappa`
(`Fintype.prod_sum`).
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Contacts Batch Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section

theorem witness_union_slot {K : Type} [Fintype K] [DecidableEq K] {q : ℕ}
    (H : Fin q → Ticket → Prop) (W : K → Ticket → Prop) (r : Fin q → K → ℚ)
    (hleaf : ∀ (i : Fin q) (S : Finset K),
      probability (fun y => H i y ∧ ∀ κ ∈ S, W κ y) ≤ probability (H i) * ∏ κ ∈ S, r i κ) :
    probability (fun b : Bucket q => history H b ∧ ∀ κ, ∃ i, W κ (b i)) ≤
      probability (history H) * ∏ κ, ∑ i, r i κ := by
  have step1 := prob_le_sum (fun b : Bucket q => history H b ∧ ∀ κ, ∃ i, W κ (b i))
    (fun (f : K → Fin q) (b : Bucket q) => history H b ∧ ∀ κ, W κ (b (f κ)))
    (by
      rintro b ⟨hb, hw⟩
      choose f hf using hw
      exact ⟨f, hb, hf⟩)
  have hf : ∀ f : K → Fin q, probability (fun b : Bucket q => history H b ∧ ∀ κ, W κ (b (f κ))) ≤
      probability (history H) * ∏ κ, r (f κ) κ := by
    intro f
    have e : probability (fun b : Bucket q => history H b ∧ ∀ κ, W κ (b (f κ))) =
        probability (history (fun i y => H i y ∧ ∀ κ, f κ = i → W κ y)) := by
      refine prob_congr fun b => ?_
      constructor
      · rintro ⟨hb, hw⟩ i
        exact ⟨hb i, fun κ hκ => by subst hκ; exact hw κ⟩
      · intro h
        exact ⟨fun i => (h i).1, fun κ => (h (f κ)).2 κ rfl⟩
    rw [e, historyProb, historyProb]
    calc ∏ i, probability (fun y => H i y ∧ ∀ κ, f κ = i → W κ y)
        ≤ ∏ i, (probability (H i) * ∏ κ ∈ Finset.univ.filter (fun κ => f κ = i), r i κ) := by
          refine Finset.prod_le_prod (fun i _ => probNN _) fun i _ => ?_
          have := hleaf i (Finset.univ.filter fun κ => f κ = i)
          refine le_trans (le_of_eq (prob_congr fun y => ?_)) this
          simp [Finset.mem_filter]
      _ = ∏ i, (probability (H i) * ∏ κ ∈ Finset.univ.filter (fun κ => f κ = i), r (f κ) κ) := by
          refine Finset.prod_congr rfl fun i _ => ?_
          congr 1
          refine Finset.prod_congr rfl fun κ hκ => ?_
          rw [(Finset.mem_filter.mp hκ).2]
      _ = (∏ i, probability (H i)) * ∏ κ, r (f κ) κ := by
          rw [Finset.prod_mul_distrib, Finset.prod_fiberwise]
  calc probability (fun b : Bucket q => history H b ∧ ∀ κ, ∃ i, W κ (b i))
      ≤ ∑ f : K → Fin q, probability (fun b : Bucket q => history H b ∧ ∀ κ, W κ (b (f κ))) := step1
    _ ≤ ∑ f : K → Fin q, probability (history H) * ∏ κ, r (f κ) κ :=
        Finset.sum_le_sum fun f _ => hf f
    _ = probability (history H) * ∏ κ, ∑ i, r i κ := by
        rw [← Finset.mul_sum, Fintype.prod_sum]

#print axioms witness_union_slot
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
