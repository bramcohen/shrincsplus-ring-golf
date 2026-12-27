import Uniform2752QuietKindList

/-! Statement and proofs; built by the lead before landing.

Adapted from `Uniform2752QuietKindList.run_kind` (same argument); changes: the index subtype `{h // κ h ≠ center}` is replaced by `{h // p h}`
for any predicate `p` with `p h ↔ κ h ≠ center`, so it can be applied where the subtype is `{h // ¬ a h = 1}`; and the kind counts are shown
to add up.
Statement first. `run_kind_pred`: for `hp : ∀ h, p h ↔ κ h ≠ center`,
`Saturate.run f ((univ : Finset {h // p h}).toList.map fun s => sideP (κ s.1)) 0 =
  Saturate.run f (probs (rates (population κ fresh) (population κ older) (population κ free))) 0`.
`population_total`: `population κ center + population κ one + population κ two + population κ fresh + population κ older + population κ free = card H`.
The hypotheses are jointly satisfiable (for example `H` empty). -/

namespace Short2755.Primary.RootGame.Alias29.PhysicalRanks
open Finset Reentry.Paired.ChainHistory
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000
noncomputable section

theorem card_kind_pred {H : Type} [Fintype H] (κ : H → Kind) (p : H → Prop)
    (hp : ∀ h, p h ↔ κ h ≠ Kind.center) (c : Kind) (hc : c ≠ Kind.center) :
    ((univ : Finset {h // p h}).filter fun s => c = κ s.1).card = population κ c := by
  unfold population
  refine Finset.card_bij (fun s _ => s.1) ?_ ?_ ?_
  · intro s hs
    simp only [mem_filter, mem_univ, true_and] at hs ⊢
    exact hs.symm
  · intro s _ t _ h
    exact Subtype.ext h
  · intro h hh
    simp only [mem_filter, mem_univ, true_and] at hh
    exact ⟨⟨h, (hp h).mpr (by rw [hh]; exact hc)⟩, by simp [hh], rfl⟩

theorem run_kind_pred {H : Type} [Fintype H] (f : ℕ → ℚ) (κ : H → Kind) (p : H → Prop)
    (hp : ∀ h, p h ↔ κ h ≠ Kind.center) :
    Saturate.run f ((univ : Finset {h // p h}).toList.map fun s => sideP (κ s.1)) 0 =
      Saturate.run f (probs (rates (population κ Kind.fresh) (population κ Kind.older)
        (population κ Kind.free))) 0 := by
  have hperm : ((univ : Finset {h // p h}).toList.map fun s => κ s.1).Perm
      (List.replicate (population κ Kind.one) Kind.one ++
        List.replicate (population κ Kind.two) Kind.two ++
        List.replicate (population κ Kind.fresh) Kind.fresh ++
        List.replicate (population κ Kind.older) Kind.older ++
        List.replicate (population κ Kind.free) Kind.free) := by
    rw [List.perm_iff_count]
    intro c
    have hL : ((univ : Finset {h // p h}).toList.map fun s => κ s.1).count c =
        ((univ : Finset {h // p h}).filter fun s => c = κ s.1).card := by
      rw [← Multiset.coe_count, ← Multiset.map_coe, Finset.coe_toList, Multiset.count_map]
      rfl
    rw [hL]
    cases c
    · have : ((univ : Finset {h // p h}).filter
          fun s => Kind.center = κ s.1).card = 0 := by
        rw [card_eq_zero, filter_eq_empty_iff]
        intro s _ h
        exact ((hp s.1).mp s.2) h.symm
      rw [this]
      simp [List.count_replicate]
    all_goals
      rw [card_kind_pred κ p hp _ (by decide)]
      simp [List.count_replicate]
  have hmap := hperm.map sideP
  rw [List.map_map] at hmap
  have e1 : sideP Kind.fresh = ((1920 : ℕ) : ℚ) / 79872 := by
    simp [sideP, tightEdge]; norm_num
  have e2 : sideP Kind.older = ((480 : ℕ) : ℚ) / 79872 := by
    simp [sideP, tightEdge]; norm_num
  have e3 : sideP Kind.free = ((240 : ℕ) : ℚ) / 79872 := by
    simp [sideP, tightEdge]; norm_num
  have e4 : sideP Kind.one = 0 := by simp [sideP, tightEdge]
  have e5 : sideP Kind.two = 0 := by simp [sideP, tightEdge]
  simp only [List.map_append, List.map_replicate, e1, e2, e3, e4, e5] at hmap
  refine (runPerm f hmap 0).trans ?_
  simp only [List.append_assoc]
  rw [run_zeros, run_zeros]
  simp [probs, rates, List.map_append, List.map_replicate]

theorem population_total {H : Type} [Fintype H] (κ : H → Kind) :
    population κ Kind.center + population κ Kind.one + population κ Kind.two +
      population κ Kind.fresh + population κ Kind.older + population κ Kind.free =
      Fintype.card H := by
  unfold population
  have hf : ∀ h ∈ (univ : Finset H), κ h ∈
      ({Kind.center, Kind.one, Kind.two, Kind.fresh, Kind.older, Kind.free} : Finset Kind) := by
    intro h _
    cases κ h <;> simp
  have := Finset.card_eq_sum_card_fiberwise hf
  rw [Finset.card_univ] at this
  rw [this]
  simp [Finset.sum_insert] <;> ring

#print axioms run_kind_pred
#print axioms population_total
end
end Short2755.Primary.RootGame.Alias29.PhysicalRanks
