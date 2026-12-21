import Uniform2754LateWeightedContext

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted

namespace Rank
variable {v : Node} {m : Marks} {k : ℕ}

theorem Context.advance (h : Context v m k) (b d u : ℕ) (a : Check)
    (all : a = .old → m.active.length = v.marks.active.length)
    (join : a = .join → m.active.length < u) :
    v.take m b d k u false a ∈ v.next b d := by
  rw [Node.next,List.mem_append]
  have free : ∀ w ∈ v.free b d m, w ∈ (splitMarks v.marks.active).flatMap (v.free b d) :=
    fun _ e => List.mem_flatMap.mpr ⟨m,h.split,e⟩
  cases a with
  | skip => exact Or.inl (free _ (by simp [Node.take,Node.free,charge,streak,Marks.update]))
  | leave => exact Or.inl (free _ (by simp [Node.take,Node.free,charge,streak,Marks.update]))
  | join =>
    apply Or.inl
    apply free
    have hlen := join rfl
    by_cases e : u = 1 ∧ k < 5
    · have off : m.active = [] := List.eq_nil_of_length_eq_zero (by omega)
      simp [Node.take,Node.free,charge,streak,Marks.update,e,off]
    · simp [Node.take,Node.free,charge,streak,Marks.update,e]
  | old =>
    by_cases ok : 0 < k ∧ k ≤ 3
    · apply Or.inr
      refine List.mem_flatMap.mpr ⟨k,h.sized ok.1 ok.2,?_⟩
      by_cases e : u = k <;>
        simp [Node.take,Node.extend,charge,streak,ok.1,ok.2,h.same (all rfl),e]
    · apply Or.inl
      apply free
      have off : ¬(0 < k ∧ k ≤ 3 ∧ u = k) := by omega
      simp only [Node.take,Node.free,charge,streak,if_neg ok,if_neg off,
        h.skip_old (all rfl) ok]
      simp [h.same (all rfl)]

#print axioms Context.advance
end Rank
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
