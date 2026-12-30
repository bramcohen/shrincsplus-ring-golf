import HeavyLogRecent2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

variable {X : Type} [Fintype X] [DecidableEq X]

namespace Log
variable {n : ℕ} {L : Type} [Fintype L] [DecidableEq L]

variable (p : Fin n → X) (i j : Fin n) (s : State n L) (l : L)

theorem written (step : j.val = i.val+1) :
    recent p j (put i s l) l = some (p i) := by
  have hi : i ∈ prior j (put i s l) l :=
    mem_filter.mpr ⟨mem_univ _,by omega,by simp [put]⟩
  have h : (prior j (put i s l) l).Nonempty := ⟨i,hi⟩
  have eq : (prior j (put i s l) l).max' h = i := by
    apply le_antisymm _ (le_max' _ _ hi)
    have lt := (mem_filter.mp (max'_mem _ h)).2.1
    omega
  rw [recent,dif_pos h,eq]

theorem unchanged (a : L) (ne : a ≠ l) (step : j.val = i.val+1) :
    recent p j (put i s l) a = recent p i s a := by
  have eq : prior j (put i s l) a = prior i s a := by
    ext w
    by_cases same : w = i
    · simp [prior,put,same,Ne.symm ne]
    simp only [prior,mem_filter,put,if_neg same,show w < j ↔ w < i by omega]
  unfold recent
  rw [eq]

variable (stamp : X → ℕ) (ok : ∀ w, stamp (p w) = w.val)
include ok in
theorem earlier (x : X) (h : recent p i s l = some x) : stamp x < i.val := by
  obtain ⟨w,hw,_,rfl,_⟩ := recent_spec p i s l x h
  rw [ok]
  exact hw

include ok in
theorem retained (step : j.val = i.val+1) (a : L) (x : X)
    (h : recent p j (put i s l) a = some x) (old : stamp x < i.val) :
    a ≠ l ∧ recent p i s a = some x := by
  by_cases e : a = l
  · subst a
    rw [written p i j s l step] at h
    rw [← Option.some.inj h,ok] at old
    exact (Nat.lt_irrefl _ old).elim
  exact ⟨e,(unchanged p i j s l a e step).symm.trans h⟩
end Log

#print axioms Log.written
#print axioms Log.unchanged
#print axioms Log.earlier
#print axioms Log.retained
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
