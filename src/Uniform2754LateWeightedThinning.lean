import Uniform2754LateWeightedCollapse
import Uniform2754LateExactPrefixNested

/-! Apply a common bound for all marked survivor sets of the same size. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted

theorem split_size {l : List ℕ} {m : Marks} (h : m ∈ splitMarks l) :
    m.active.length + m.retired.length = l.length := by
  induction l generalizing m with
  | nil =>
    simp only [splitMarks,List.mem_singleton] at h
    subst m
    rfl
  | cons a l ih =>
    rw [splitMarks] at h
    obtain ⟨q,hq,hm⟩ := List.mem_flatMap.mp h
    have := ih hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl|rfl <;> simp only [List.length_cons] <;> omega

variable {price : Price} {r : Row} {t : ℕ} {s u : State} {f : State → ℚ}

theorem step_mix (eq : u.reset r t = s) (size : s.marks.active.length ≤ s.center)
    (b : ℕ → ℚ)
    (cap : ∀ m ∈ splitMarks s.marks.active, ∀ a ≤ s.center - s.marks.active.length,
      afterThin price r t f s m a ≤ b (a+m.active.length)) :
    step price r t f u ≤ mix s.center b := by
  rw [step_nested price r t f s u eq]
  dsimp only
  have h := split_mix s.marks.active (s.center - s.marks.active.length) b
  rw [Nat.sub_add_cancel size] at h
  rw [←h]
  apply List.sum_le_sum
  intro m hm
  unfold mix
  apply List.sum_le_sum
  intro a ha
  exact mul_le_mul_of_nonneg_left (cap m hm a (Nat.le_of_lt_succ (List.mem_range.mp ha)))
    (by positivity)

theorem step_thin (eq : u.reset r t = s) (size : s.marks.active.length ≤ s.center)
    (φ : ℚ) (b : ℕ → ℚ)
    (cap : ∀ m ∈ splitMarks s.marks.active, ∀ a ≤ s.center - s.marks.active.length,
      let i := a+m.active.length
      afterThin price r t f s m a ≤ φ^(s.center-i) * b i / 2^s.center) :
    step price r t f u ≤ thin φ b s.center 0 := by
  rw [←mix_thin]
  simp only [zero_add]
  exact step_mix eq size _ cap

#print axioms step_thin
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
