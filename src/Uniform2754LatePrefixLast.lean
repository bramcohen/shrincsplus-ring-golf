import Uniform2754LatePrefixErase

/-! The last observation is updated by active lanes and logged uses.
An inactive lane has a noncentral site at its last observation. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
open scoped Classical
noncomputable section
variable {C L : ℕ → Prop} {t u : ℕ}

def lastObs (C L : ℕ → Prop) := finalDate (seen C L)

theorem lastObs_bound (C L : ℕ → Prop) (t : ℕ) :
    lastObs C L t ≤ t ∧ seen C L (lastObs C L t) ∧
      ∀ u ≤ t, seen C L u → u ≤ lastObs C L t := by
  unfold lastObs
  induction t with
  | zero => exact ⟨le_rfl,trivial,fun _ le _ => le⟩
  | succ t ih =>
    rw [finalDate]
    split
    · rename_i h
      exact ⟨le_rfl,h,fun _ le _ => le⟩
    · rename_i miss
      refine ⟨Nat.le_succ_of_le ih.1,ih.2.1,?_⟩
      intro u le h
      have ne : u ≠ t+1 := fun e => miss (e ▸ h)
      exact ih.2.2 u (by omega) h

theorem lastObs_off (off : ¬live C L t) : ¬C (lastObs C L t) := by
  intro same
  obtain ⟨le,h,last⟩ := lastObs_bound C L t
  have lt : lastObs C L t < t := lt_of_le_of_ne le fun e => off (e ▸ (show live C L _ from ⟨h,same⟩))
  exact (Nat.not_succ_le_self _) (last _ lt (.inl ⟨h,same⟩))

theorem lastObs_step (C L : ℕ → Prop) (t : ℕ) :
    lastObs C L (t+1) = if live C L t ∨ L (t+1) then t+1 else lastObs C L t := by
  unfold lastObs
  rw [finalDate]
  by_cases h : live C L t ∨ L (t+1)
  · rw [if_pos h,if_pos (show seen C L (t+1) from h)]
  · rw [if_neg h,if_neg (show ¬seen C L (t+1) from h)]

theorem lastObs_mono (C L : ℕ → Prop) {u t : ℕ} (le : u ≤ t) : lastObs C L u ≤ lastObs C L t :=
  (lastObs_bound C L t).2.2 _ (Nat.le_trans (lastObs_bound C L u).1 le) (lastObs_bound C L u).2.1

theorem lastObs_zero (C L : ℕ → Prop) : lastObs C L 0 = 0 := rfl

#print axioms lastObs_off
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
