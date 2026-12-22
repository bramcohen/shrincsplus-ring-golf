import Uniform2754LateWeightedAdvance

/-! Preserve the constraints on the active cohort and the length of its run. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted

namespace Rank
variable {v : Node} {m : Marks} {k u : ℕ} {a : Check}

structure Admissible (v : Node) (m : Marks) (k u : ℕ) (a : Check) : Prop extends Context v m k where
  stay : a = .old → m.active.length = v.marks.active.length
  old : a = .old → k ≤ u
  keep : m.active.length ≤ u
  join : a = .join → m.active.length < u

def FitsCount (v : Node) (k : ℕ) : Prop :=
  v.marks.active.length ≤ k ∧
  (v.run ≠ 0 → v.marks.active.length = k ∧ 0 < k ∧ k ≤ 3)

theorem Admissible.preserve (h : Admissible v m k u a) (b d : ℕ) :
    FitsCount (v.take m b d k u false a).arrange u := by
  have sm := h.small
  have le := h.keep
  simp only [FitsCount,Node.take,Node.arrange,Marks.sort,List.length_mergeSort,Bool.false_eq_true,
    if_false,Node.split]
  cases a with
  | skip => simp [Marks.update,streak,le]
  | leave => simp [Marks.update,streak,le]
  | join =>
    have jl := h.join rfl
    simp only [Marks.update,List.length_cons,streak]
    split <;> omega
  | old =>
    have same := h.stay rfl
    have hi := h.old rfl
    simp only [Marks.update,streak]
    split_ifs <;> simp only [List.length_append,List.length_map,List.length_replicate] <;> omega

theorem Admissible.next (h : Admissible v m k u a) (b d : ℕ) :
    v.take m b d k u false a ∈ v.next b d :=
  h.toContext.advance b d u a h.stay h.join

end Rank
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
