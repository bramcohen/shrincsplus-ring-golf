import Uniform2752FinalPGuardArrivals
import Uniform2754ChainHistoryCounts

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart): the side-probability list of the slots, read by kind, is the arrival list of the generator up to
zeros.
Statement first. For `κ : H → Kind` (the kind of each slot), put `sideP c = tightEdge c * 30 / 9984` (so `fresh`, `older`, `free` give
`1920/79872`, `480/79872`, `240/79872` and `center`, `one`, `two` give `0`). `run_kind`: for every `f`,
`Saturate.run f ((univ : Finset {h // κ h ≠ center}).toList.map fun s => sideP (κ s.1)) 0 =
  Saturate.run f (probs (rates (population κ fresh) (population κ older) (population κ free))) 0`.
It is `runPerm` for the list of kinds `fresh^a older^b free^c one^d two^e` (counts of the kinds, by `List.perm_iff_count`) and
`run_zeros` (`Saturate.run f (0 :: l) i = Saturate.run f l i`).
The hypotheses are jointly satisfiable (for example `H` empty). -/

namespace Short2755.Primary.RootGame.Alias29.PhysicalRanks
open Finset Reentry.Paired.ChainHistory
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000
noncomputable section

theorem run_zero_cons (f : ℕ → ℚ) (l : List ℚ) (i : ℕ) :
    Saturate.run f (0 :: l) i = Saturate.run f l i := by
  simp [Saturate.run]

theorem run_zeros (f : ℕ → ℚ) (n : ℕ) (l : List ℚ) (i : ℕ) :
    Saturate.run f (List.replicate n 0 ++ l) i = Saturate.run f l i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.replicate_succ, List.cons_append, run_zero_cons, ih]

def sideP (c : Kind) : ℚ := ((tightEdge c : ℕ) : ℚ) * 30 / 9984

theorem card_kind_sub {H : Type} [Fintype H] (κ : H → Kind) (c : Kind) (hc : c ≠ Kind.center) :
    ((univ : Finset {h // κ h ≠ Kind.center}).filter fun s => c = κ s.1).card = population κ c := by
  unfold population
  refine Finset.card_bij (fun s _ => s.1) ?_ ?_ ?_
  · intro s hs
    simp only [mem_filter, mem_univ, true_and] at hs ⊢
    exact hs.symm
  · intro s _ t _ h
    exact Subtype.ext h
  · intro h hh
    simp only [mem_filter, mem_univ, true_and] at hh
    exact ⟨⟨h, by rw [hh]; exact hc⟩, by simp [hh], rfl⟩

theorem run_kind {H : Type} [Fintype H] (f : ℕ → ℚ) (κ : H → Kind) :
    Saturate.run f ((univ : Finset {h // κ h ≠ Kind.center}).toList.map fun s => sideP (κ s.1)) 0 =
      Saturate.run f (probs (rates (population κ Kind.fresh) (population κ Kind.older)
        (population κ Kind.free))) 0 := by
  have hperm : ((univ : Finset {h // κ h ≠ Kind.center}).toList.map fun s => κ s.1).Perm
      (List.replicate (population κ Kind.one) Kind.one ++
        List.replicate (population κ Kind.two) Kind.two ++
        List.replicate (population κ Kind.fresh) Kind.fresh ++
        List.replicate (population κ Kind.older) Kind.older ++
        List.replicate (population κ Kind.free) Kind.free) := by
    rw [List.perm_iff_count]
    intro c
    have hL : ((univ : Finset {h // κ h ≠ Kind.center}).toList.map fun s => κ s.1).count c =
        ((univ : Finset {h // κ h ≠ Kind.center}).filter fun s => c = κ s.1).card := by
      rw [← Multiset.coe_count, ← Multiset.map_coe, Finset.coe_toList, Multiset.count_map]
      rfl
    rw [hL]
    cases c
    · have : ((univ : Finset {h // κ h ≠ Kind.center}).filter
          fun s => Kind.center = κ s.1).card = 0 := by
        rw [card_eq_zero, filter_eq_empty_iff]
        intro s _ h
        exact s.2 h.symm
      rw [this]
      simp [List.count_replicate]
    all_goals
      rw [card_kind_sub κ _ (by decide)]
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

#print axioms run_kind
end
end Short2755.Primary.RootGame.Alias29.PhysicalRanks
