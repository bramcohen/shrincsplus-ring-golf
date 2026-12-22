import Uniform2754LateWeightedPreserve
import Uniform2754LateWeightedCredit

/-! The history witness passed to the induction at the next date. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted

namespace Rank
variable {v : Node} {m : Marks} {k u t : ℕ} {a : Check}

theorem Admissible.child (h : Admissible v m k u a)
    (hv : v ∈ layer (t/4) (t%4)) :
    let w := v.take m (t/4) (t%4) k u false a
    let next := nextNode t false w
    next ∈ layer ((t+1)/4) ((t+1)%4) ∧ FitsCount next u ∧
      next.run = if t%4 = 3 then 0 else streak v.run k u a := by
  dsimp only
  by_cases close : t%4 = 3
  · rw [show (t+1)%4=0 by omega]
    simp [nextNode,close,layer,FitsCount]
  · rw [show (t+1)%4=t%4+1 by omega,show (t+1)/4=t/4 by omega,layer]
    simp only [nextNode,beq_eq_false_iff_ne.mpr close,Bool.false_or,Bool.false_eq_true,
      if_false,if_neg close]
    refine ⟨List.mem_flatMap.mpr ⟨v,hv,?_⟩,h.preserve _ _,rfl⟩
    exact List.mem_map.mpr ⟨_,h.next _ _,rfl⟩

structure Ready (t : ℕ) (v : Node) (s : State) : Prop where
  walk : v ∈ layer (t/4) (t%4)
  marks : v.marks = s.marks
  count : FitsCount v s.center
  pending : s.pending → v.run = 0

theorem Ready.first (n : ℕ) : Ready 0 {} ⟨n,n,false,0,0,{}⟩ := by
  constructor <;> simp [layer,FitsCount]

theorem Ready.reset {s : State} (h : Ready t v s) (r : Row) :
    Ready t v (s.reset r t) := by
  unfold State.reset
  split
  · exact ⟨h.walk,h.marks,h.count,h.pending⟩
  · exact h

theorem Ready.context {s : State} (h : Ready t v s) (hm : m ∈ splitMarks s.marks.active) :
    Context v m s.center :=
  ⟨by rw [h.marks]; exact hm,h.count.1,fun e => (h.count.2 e).1⟩

#print axioms Admissible.child
end Rank
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
