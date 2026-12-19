import Uniform2754HighSourceOrderedEventBlockCover
/-!
The union over witness assignments (amine).  Built and axiom-checked (standard axioms only).  No `sorry`.  Additive.

`witness_union` : cells `K` (a finite type), a witness relation `W kappa y` (helper `y` witnesses cell `kappa`), and a per-cell rate `r`.  If for every helper slot `i` and every set `S` of cells

  P(H i and y witnesses every cell of S) <= P(H i) * prod_{kappa in S} r kappa       (`hleaf`, priced by primary)

then

  P(history H and every cell is witnessed by some helper) <= P(history H) * prod_kappa (q * r kappa).

Proof: every witnessed event lies in the union over assignments `f : K -> Fin q` (not necessarily injective); for a fixed `f` the event is `history` of the grouped events `H i and y witnesses f^-1(i)`, so it factors by `historyProb`; the product over slots regroups over cells (`prod_fiberwise`); there are `q^|K|` assignments.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section

theorem witness_union {K : Type} [Fintype K] [DecidableEq K] {q : ℕ} (H : Fin q → Ticket → Prop)
    (W : K → Ticket → Prop) (r : K → ℚ)
    (hleaf : ∀ (i : Fin q) (S : Finset K),
      probability (fun y => H i y ∧ ∀ κ ∈ S, W κ y) ≤ probability (H i) * ∏ κ ∈ S, r κ) :
    probability (fun b : Bucket q => history H b ∧ ∀ κ, ∃ i, W κ (b i)) ≤
      probability (history H) * ∏ κ, ((q : ℚ) * r κ) := by
  have step1 := prob_le_sum (fun b : Bucket q => history H b ∧ ∀ κ, ∃ i, W κ (b i))
    (fun (f : K → Fin q) (b : Bucket q) => history H b ∧ ∀ κ, W κ (b (f κ)))
    (by
      rintro b ⟨hb, hw⟩
      choose f hf using hw
      exact ⟨f, hb, hf⟩)
  have hf : ∀ f : K → Fin q, probability (fun b : Bucket q => history H b ∧ ∀ κ, W κ (b (f κ))) ≤
      probability (history H) * ∏ κ, r κ := by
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
        ≤ ∏ i, (probability (H i) * ∏ κ ∈ Finset.univ.filter (fun κ => f κ = i), r κ) := by
          refine Finset.prod_le_prod (fun i _ => probNN _) fun i _ => ?_
          have := hleaf i (Finset.univ.filter fun κ => f κ = i)
          refine le_trans (le_of_eq (prob_congr fun y => ?_)) this
          simp [Finset.mem_filter]
      _ = (∏ i, probability (H i)) * ∏ κ, r κ := by
          rw [Finset.prod_mul_distrib, Finset.prod_fiberwise]
  calc probability (fun b : Bucket q => history H b ∧ ∀ κ, ∃ i, W κ (b i))
      ≤ ∑ f : K → Fin q, probability (fun b : Bucket q => history H b ∧ ∀ κ, W κ (b (f κ))) := step1
    _ ≤ ∑ f : K → Fin q, probability (history H) * ∏ κ, r κ := Finset.sum_le_sum fun f _ => hf f
    _ = probability (history H) * ∏ κ, ((q : ℚ) * r κ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul,
          Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
        push_cast
        ring

#print axioms witness_union
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
