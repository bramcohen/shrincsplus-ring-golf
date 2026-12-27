import Uniform2752QuietModes

/-! Statement and proofs; built by the lead before landing.

Adapted from the proof of `coupledPairCard_eleven` (Uniform2752FinalPHistoryCardV2); changes: the union of the first-member slices
is exposed as a statement, and the quiet row is applied to it.
Statement first. For `CoupledPair4 k z 11 A B` and `U = univ.biUnion A`:
`coupled_union_quiet`: `QuietHistory k z 11 U`;
`coupled_union_card`: `U.card = ∑ p, (A p).card` (the slices are pairwise disjoint);
`coupled_union_row`: `Bounds c (distribution (routeOf k) U (39/40 * (width k - 1) * 2^44) c) 0 (5/9984)` at the guard site `c`
(the same row as `quiet_row`, now for the union of the first members).
The hypotheses are jointly satisfiable (a single off-root helper pair). -/

namespace Uniform2754.ChainDetailed.Product
open Finset Short2755.Primary.RootGame Short2755.Primary.RootGame.Alias29
open Reentry Contacts Paths PhysicalRanks
open scoped Classical BigOperators NNRat
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 8000
noncomputable section

theorem coupled_disjoint (k : Fin 3) (z : Reentry.Core k)
    (A B : Reentry.Prefix4 k → Finset (Reentry.Core k)) (hC : CoupledPair4 k z 11 A B) :
    Set.PairwiseDisjoint (↑(univ : Finset (Reentry.Prefix4 k))) A := by
  intro p₁ _ p₂ _ hne
  refine Finset.disjoint_left.mpr fun x hx₁ hx₂ => hne ?_
  have e₁ := (hC.2 p₁).2.2.2.1 x hx₁
  have e₂ := (hC.2 p₂).2.2.2.1 x hx₂
  exact Prod.ext (e₁.1.symm.trans e₂.1) (e₁.2.1.symm.trans e₂.2.1)

theorem coupled_union_card (k : Fin 3) (z : Reentry.Core k)
    (A B : Reentry.Prefix4 k → Finset (Reentry.Core k)) (hC : CoupledPair4 k z 11 A B) :
    (univ.biUnion A).card = ∑ p₄ : Reentry.Prefix4 k, (A p₄).card :=
  card_biUnion (coupled_disjoint k z A B hC)

theorem coupled_union_quiet (k : Fin 3) (z : Reentry.Core k)
    (A B : Reentry.Prefix4 k → Finset (Reentry.Core k)) (hC : CoupledPair4 k z 11 A B) :
    QuietHistory k z 11 (univ.biUnion A) := by
  obtain ⟨p₀, hpA, _⟩ := hC.1
  have hU_ne : (univ.biUnion A).Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hpA
    exact ⟨x₀, mem_biUnion.mpr ⟨p₀, mem_univ p₀, hx₀⟩⟩
  refine ⟨hU_ne, Reentry.injectionSparse (Reentry.routeOf k) ?_, ?_⟩
  · intro x _ y _ hfst hdir
    exact (Reentry.canonical k).2 x y hfst hdir
  · intro x hx
    obtain ⟨p₄, _, hxp⟩ := mem_biUnion.mp hx
    have hx_prop := (hC.2 p₄).2.2.2.1 x hxp
    have hp_ne : p₄.1 ≠ z.1 := by
      intro heq
      rw [((hC.2 p₄).1 heq).1] at hxp
      exact notMem_empty x hxp
    exact ⟨hx_prop.1.trans_ne hp_ne, hx_prop.2.2.1, hx_prop.2.2.2⟩

theorem coupled_union_row (k : Fin 3) (z : Reentry.Core k)
    (A B : Reentry.Prefix4 k → Finset (Reentry.Core k)) (hC : CoupledPair4 k z 11 A B) :
    Bounds ((fromRoute (Reentry.coreWord k z)).site 44)
      (distribution (Reentry.routeOf k) (univ.biUnion A)
        (39 / 40 * ((Event.width k - 1 : ℕ) : ℚ) * 2 ^ 44) ((fromRoute (Reentry.coreWord k z)).site 44))
      0 (5 / 9984) :=
  quiet_row k z _ (coupled_union_quiet k z A B hC)

#print axioms coupled_union_card
#print axioms coupled_union_quiet
#print axioms coupled_union_row
end
end Uniform2754.ChainDetailed.Product
