import ReaderMeasureSupport2752

/-! The unique successful record decides which letters are required.
See ReaderMeasureSpace2752, Computing the common retained record. -/
namespace Uniform2752.Reuse.Mask.LogRows
open ShrincsGolf Alias29.Shortage
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 16000

variable {J : Type} {l : ℕ} {D : Finset Query}

namespace Cylinders
variable (C : Cylinders J l) (v : J → Ans)

def need (j : J) := ∀ r o, C.success r o → matchesBlock r v → (r j).isSome = true

theorem need_iff {r : J → Option Ans} {o : Opp l} (ok : C.success r o)
    (hv : matchesBlock r v) (j : J) : C.need v j ↔ (r j).isSome = true := by
  refine ⟨fun h => h r o ok hv,?_⟩
  intro h s p good hs
  rw [(C.common s r p o good ok
    (fun i x y a b => (hs i x a).symm.trans (hv i y b))).1]
  exact h

theorem need_same {w : J → Ans} (t : C.Together v w) : C.need v = C.need w := by
  rcases t with rfl | ⟨r,o,ok,hv,hw⟩
  · rfl
  funext j
  exact propext ((C.need_iff v ok hv j).trans (C.need_iff w ok hw j).symm)

theorem keep_need (b : J → D) (K : D → Prop) (x : D → Ans)
    (incl : ∀ j, C.need (fun i => x (b i)) j → K (b j)) : C.Kept b K x := by
  classical
  by_cases h : ∃ r o, C.success r o ∧ matchesBlock r (fun i => x (b i))
  · obtain ⟨r,o,ok,hx⟩ := h
    refine .inr ⟨r,o,ok,hx,fun j a e => incl j ((C.need_iff _ ok hx j).mpr ?_)⟩
    rw [e] <;> rfl
  exact .inl fun j => incl j fun r o ok hx => (h ⟨r,o,ok,hx⟩).elim

#print axioms need_iff
#print axioms need_same
#print axioms keep_need
end Cylinders

namespace Step
variable {A : Type} {L : RowLayout D A} {H : Set D} (s : Step L H l)
    (hb : Alias29.U2754.Images.Bank.book ⊆ D) (P : ∀ a, Paid (L.J a) l)
    (x y : D → Ans)

def need (d : D) :=
  ∃ a t c, s.tag hb a x = some (a,t,c) ∧ ∃ j, L.block a j = d ∧
    ((P a).successes t c).need (fun i => x (L.block a i)) j

theorem keep_need (K : D → Prop) (incl : ∀ d, s.need hb P x d → K d) (a : A) :
    s.kept hb P a K x := by
  intro t c e
  exact ((P a).successes t c).keep_need _ _ _ fun j h =>
    incl _ ⟨a,t,c,e,j,rfl,h⟩

theorem need_same (tags : ∀ a, s.tag hb a x = s.tag hb a y)
    (both : ∀ a, s.compatible hb P a x y) : s.need hb P x = s.need hb P y := by
  funext d
  apply propext
  unfold need
  refine exists_congr fun a => exists_congr fun t => exists_congr fun c => ?_
  rw [← tags a]
  refine and_congr_right fun e => ?_
  rw [((P a).successes t c).need_same _ (both a t c e)]

#print axioms keep_need
#print axioms need_same
end Step
end
end Uniform2752.Reuse.Mask.LogRows
