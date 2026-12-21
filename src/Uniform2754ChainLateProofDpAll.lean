import Uniform2754ChainLateProofDpNext

/-! Combine live and departed masks when a block closes. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.CensusDp
open Finset
variable {I : Type} [DecidableEq I] {A : ℕ → Finset I} {b t : ℕ} {C S V : Finset I}

noncomputable def allMasks (A : ℕ → Finset I) (b t : ℕ) :=
  maskList (wordAt A b t) (tracked A b t)

theorem all_perm (A : ℕ → Finset I) (b t : ℕ) (V : Finset I) :
    (liveList A b t V ++ deadList A b t V).Perm (allMasks A b t) := by
  let M := tracked A b t
  have dis : Disjoint (M ∩ V) (M \ V) :=
    disjoint_left.mpr fun _ a d => (mem_sdiff.mp d).2 (mem_inter.mp a).2
  have eq : M ∩ V ∪ M \ V = M := by
    ext i; simp only [mem_union,mem_sdiff,mem_inter]; tauto
  have h := mask_union (wordAt A b t) dis
  rw [eq] at h
  exact h

theorem result_all (eq : t/4 = b) {test pad : ℕ} (sub : S ⊆ C)
    (agree : tracked A b t ∩ S = tracked A b t ∩ V)
    (up : Update (tracked A b t) (A t) V test pad) :
    let p := resultMasks A b t C S test pad
    (p.1 ++ p.2).Perm (allMasks A b (t+1)) := by
  obtain ⟨l,r⟩ := result_perm eq sub agree up
  exact (l.append r).trans (all_perm _ _ _ _)

theorem nonzero_word (A : ℕ → Finset I) (b t : ℕ) (i : I) :
    wordAt A b t i ≠ 0 ↔ i ∈ tracked A b t := by
  constructor
  · exact fun ne => Classical.byContradiction fun h => ne (word_zero A b h)
  · intro m h
    obtain ⟨u,lt,block,hit⟩ := (tracked_iff _ _ _ _).mp m
    have e : 4*b + u%4 = u := by omega
    have bit := (word_bit A b t i (u%4)).mpr ⟨by omega,by omega,by rwa [e]⟩
    simp [h] at bit

theorem all_nonzero (A : ℕ → Finset I) (b t : ℕ) :
    0 ∉ allMasks A b t := by
  intro h
  obtain ⟨i,hi,e⟩ := List.mem_map.mp ((mask_perm _ _).mem_iff.mp h)
  exact (nonzero_word _ _ _ _).mpr (mem_toList.mp hi) e

#print axioms result_all
#print axioms all_nonzero
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.CensusDp
