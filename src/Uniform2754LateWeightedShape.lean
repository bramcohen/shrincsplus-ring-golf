import Uniform2754LateWeightedPreserve

/-! Local rank restrictions on a move after thinning. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted

namespace Rank
variable {r : Row} {s : State} {t i a mode : ℕ} {w : Move}

structure Shape (k i t j : ℕ) (w : Move) : Prop where
  keep : i ≤ w.center
  join : w.check = .join → i < w.center
  old : w.check = .old → i = k
  last : t = j → w.check = .old
  pair : w.pending → w.check = .skip

theorem shape_active {n b : ℕ} {f : Bool}
    (h : w ∈ activate r t s i n b f) (le : i ≤ n) (lt : t ≠ r.last) :
    Shape s.center i t r.last w := by
  unfold activate at h
  dsimp only at h
  generalize (if t < r.start then t else t-r.start) = age at h
  split at h
  · contradiction
  rcases List.mem_append.mp h with h|h
  · split at h
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl|rfl <;> constructor <;> simp [le,lt] <;> omega
    · contradiction
  · split at h
    · obtain ⟨c,_,hc⟩ := List.mem_flatMap.mp h
      split at hc
      · rw [List.mem_singleton] at hc
        subst w
        constructor <;> simp [le,lt]
      · contradiction
    · contradiction

theorem shape_moves (h : w ∈ moves r t s i a mode) (stop : t = r.last → i = s.center) :
    Shape s.center i t r.last w := by
  unfold moves at h
  dsimp only at h
  by_cases e : t = r.last
  · simp only [e,beq_self_eq_true,Bool.true_or,if_true,List.mem_singleton] at h
    subst w
    constructor <;> simp [stop e]
  · simp only [beq_eq_false_iff_ne.mpr e,Bool.false_or, Bool.false_eq_true,if_false] at h
    rcases List.mem_append.mp h with h|h
    · split at h
      · rw [List.mem_singleton] at h
        subst w
        constructor <;> simp [e]
        split <;> simp_all
      · contradiction
    · obtain ⟨f,_,hf⟩ := List.mem_flatMap.mp h
      exact shape_active hf (by omega) e

theorem Shape.valid {v : Node} {m : Marks} {k j : ℕ}
    (g : Shape k (a+m.active.length) t j w)
    (ctx : Context v m k) (le : a ≤ k - v.marks.active.length) :
    Admissible v m k w.center w.check := by
  have size := split_size ctx.split
  have sm := ctx.small
  have keep := g.keep
  refine ⟨ctx,?_,?_,by omega,?_⟩
  · intro e
    have := g.old e
    omega
  · intro e
    rw [←g.old e]
    exact keep
  · intro e
    have := g.join e
    omega

#print axioms shape_moves
end Rank
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
