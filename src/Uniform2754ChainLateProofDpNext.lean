import Uniform2754ChainLateProofDpUpdate

/-! Each labeled transition updates the two lists used by the fold. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.CensusDp
open Finset
variable {I : Type} [DecidableEq I] {A : ℕ → Finset I} {b t : ℕ} {C S V : Finset I}

noncomputable def liveList (A : ℕ → Finset I) (b t : ℕ) (V : Finset I) :=
  maskList (wordAt A b t) (tracked A b t ∩ V)

noncomputable def deadList (A : ℕ → Finset I) (b t : ℕ) (V : Finset I) :=
  maskList (wordAt A b t) (tracked A b t \ V)

noncomputable def resultMasks (A : ℕ → Finset I) (b t : ℕ) (C S : Finset I)
    (test pad : ℕ) :=
  let L := lanes (wordAt A b t) (tracked A b t ∩ C)
  let q := partitionMasks (wordAt A b t) L (S ∩ L.toFinset)
  stepMasks (dateMask t) test pad q.1 (q.2 ++ deadList A b t C)

theorem result_perm (eq : t/4 = b) {test pad : ℕ} (sub : S ⊆ C)
    (agree : tracked A b t ∩ S = tracked A b t ∩ V)
    (up : Update (tracked A b t) (A t) V test pad) :
    let p := resultMasks A b t C S test pad
    p.1.Perm (liveList A b (t+1) V) ∧ p.2.Perm (deadList A b (t+1) V) := by
  obtain ⟨a,c⟩ := labeled_step (wordAt A b t) sub agree (dateMask t) test pad
  obtain ⟨l,r⟩ := update_masks eq up
  exact ⟨a.trans l,c.trans r⟩

theorem normalize_masks (A : ℕ → Finset I) (b t : ℕ) (V : Finset I)
    (pending : Bool) (count flags bucket : ℕ) :
    let h : Hist := ⟨V.card,pending,count,flags,liveList A b t V,deadList A b t V,bucket⟩
    normalize h = h := by
  have e (M : Finset I) : ordered (maskList (wordAt A b t) M) =
      maskList (wordAt A b t) M := ordered_eq (mask_perm _ _)
  dsimp only [normalize,liveList,deadList]
  exact congrArg₂ (fun l r => Hist.mk V.card pending count flags l r bucket)
    (e _) (e _)

theorem next_history (eq : t/4 = b) {test pad : ℕ} (sub : S ⊆ C)
    (agree : tracked A b t ∩ S = tracked A b t ∩ V)
    (up : Update (tracked A b t) (A t) V test pad)
    (pending : Bool) (count flags bucket : ℕ) :
    let p := resultMasks A b t C S test pad
    normalize ⟨V.card,pending,count,flags,p.1,p.2,bucket⟩ =
      ⟨V.card,pending,count,flags,liveList A b (t+1) V,deadList A b (t+1) V,bucket⟩ := by
  obtain ⟨l,r⟩ := result_perm eq sub agree up
  exact (normalized_eq V.card pending count flags bucket l r).trans
    (normalize_masks _ _ _ _ _ _ _ _)

theorem begin_masks (A : ℕ → Finset I) (b : ℕ) (V : Finset I) :
    liveList A b (4*b) V = [] ∧ deadList A b (4*b) V = [] := by
  simp [liveList,deadList,empty_block A b _ le_rfl,maskList,ordered]

#print axioms next_history
#print axioms begin_masks
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.CensusDp
