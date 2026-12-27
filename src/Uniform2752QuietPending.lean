import Uniform2752QuietSlotRows

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart): facts about the slots of a valid witness that the lifted rates of the guard bound use.
Statement first. `pending_of_nonhistory`: for `validWitnessV2 k q 11 s w` and a slot `h` whose mode is not `history`, `(w.2.1 h).toStatus = .pending`
(`quiet` and `pinned4` by their clauses, a pair member by the pair clause). `coupled_of_active`: for an active pair `m`,
`CoupledPair4 k w.1 11 (w.2.2.2.2.1 m) (w.2.2.2.2.2 m)`. `kind_facts`: for every kind `c`, `0 ≤ targetMass c`,
`0 ≤ tightEdge c * 5 / 9984` and `targetMass c + 6 * (tightEdge c * 5 / 9984) ≤ 1`; `kind_pending`: `kind 11 .pending = .free`.
The hypotheses are jointly satisfiable (for example `q = 0`). -/

namespace Uniform2754.ChainDetailed.Product
open Finset Short2755.Primary.RootGame Short2755.Primary.RootGame.Alias29
open Reentry Contacts Paths PhysicalRanks ChainCompact
open scoped Classical BigOperators NNRat
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
noncomputable section

theorem pending_of_nonhistory (k : Fin 3) {q : ℕ} {s : Mix.State} (w : WitnessV2 k q 11)
    (hw : validWitnessV2 k q 11 s w) (h : Fin q) (hmd : w.2.2.1 h ≠ SlotModeV2.history) :
    (w.2.1 h).toStatus = Paired.Status.pending := by
  obtain ⟨hs, hsingle, hpair⟩ := hw
  rcases hmd' : w.2.2.1 h with ⟨⟩ | ⟨⟨⟩ | ⟨⟨⟩ | ⟨m | m⟩⟩⟩
  · exact absurd hmd' hmd
  · exact ((hsingle h).2.1 hmd').1
  · exact ((hsingle h).2.2 hmd').2.1
  · rcases hpair m with ⟨hF₁, _⟩ | ⟨_, h₁, h₂, _, hF₁, _, hg₁, _, _⟩
    · have : h ∈ (∅ : Finset (Fin q)) := hF₁ ▸ mem_filter.mpr ⟨mem_univ h, hmd'⟩
      exact (notMem_empty h this).elim
    · have hh₁ : h = h₁ := mem_singleton.mp (hF₁ ▸ mem_filter.mpr ⟨mem_univ h, hmd'⟩)
      rw [hh₁]
      exact hg₁
  · rcases hpair m with ⟨_, hF₂⟩ | ⟨_, h₁, h₂, _, _, hF₂, _, hg₂, _⟩
    · have : h ∈ (∅ : Finset (Fin q)) := hF₂ ▸ mem_filter.mpr ⟨mem_univ h, hmd'⟩
      exact (notMem_empty h this).elim
    · have hh₂ : h = h₂ := mem_singleton.mp (hF₂ ▸ mem_filter.mpr ⟨mem_univ h, hmd'⟩)
      rw [hh₂]
      exact hg₂

theorem coupled_of_active (k : Fin 3) {q : ℕ} {s : Mix.State} (w : WitnessV2 k q 11)
    (hw : validWitnessV2 k q 11 s w) (m : Fin 4) (hm : m ∈ activePairSlots w) :
    CoupledPair4 k w.1 11 (w.2.2.2.2.1 m) (w.2.2.2.2.2 m) := by
  obtain ⟨hs, hsingle, hpair⟩ := hw
  rcases hpair m with ⟨hF₁, _⟩ | ⟨_, h₁, h₂, _, _, _, _, _, hC⟩
  · exfalso
    simp only [activePairSlots, mem_filter, mem_univ, true_and] at hm
    obtain ⟨h, hh⟩ := hm
    have : h ∈ (∅ : Finset (Fin q)) := hF₁ ▸ hh
    exact notMem_empty h this
  · exact hC

theorem kind_facts (c : Paired.ChainHistory.Kind) :
    0 ≤ Paired.ChainHistory.targetMass c ∧
      0 ≤ ((Paired.ChainHistory.tightEdge c : ℕ) : ℚ) * 5 / 9984 ∧
      Paired.ChainHistory.targetMass c + 6 * (((Paired.ChainHistory.tightEdge c : ℕ) : ℚ) * 5 / 9984) ≤ 1 := by
  cases c <;> norm_num [Paired.ChainHistory.targetMass, Paired.ChainHistory.tightEdge]

theorem kind_pending : Paired.ChainHistory.kind 11 Paired.Status.pending = Paired.ChainHistory.Kind.free := rfl

#print axioms pending_of_nonhistory
#print axioms coupled_of_active
#print axioms kind_facts
end
end Uniform2754.ChainDetailed.Product
