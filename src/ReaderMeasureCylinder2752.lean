import Uniform2752ReaderRowsLog

/-! Common records preserve every upper zero decision, ReaderMeasureSpace2752. -/
namespace Uniform2752.Reuse.Mask.LogRows
open ShrincsGolf Alias29.Shortage Alias29.U2754.Images
open Uniform2752.CountScreen (newCT)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 28000
set_option maxHeartbeats 2200000
attribute [local irreducible] layoutDeep

variable {J : Type} {l : ℕ} {u v : J → Ans}

def Cylinders.Together (C : Cylinders J l) (u v : J → Ans) : Prop :=
  u = v ∨ ∃ r o, C.success r o ∧ Cylinders.matchesBlock r u ∧ Cylinders.matchesBlock r v

theorem Cylinders.Together.same {C : Cylinders J l} (h : C.Together u v) :
    C.select u = C.select v := by
  rcases h with rfl | ⟨r,o,ok,hu,hv⟩
  · rfl
  exact (C.select_of_success ok hu).trans (C.select_of_success ok hv).symm

theorem Paid.same_zero (P : Paid J l) {t : Tri l} {c : Fin (newCT (l+1))}
    (h : (P.successes t c).Together u v) : P.zero t c u ↔ P.zero t c v := by
  rcases h with rfl | ⟨r,o,ok,hu,hv⟩
  · rfl
  exact iff_of_false (P.separate t c u r o ok hu) (P.separate t c v r o ok hv)

namespace Step
variable {D : Finset Query} {A : Type} {R : RowLayout D A} {H : Set D}
    (s : Step R H l) (hb : Bank.book ⊆ D) (P : ∀ a, Paid (R.J a) l)
    (a : A) (x y : D → Ans)

def compatible : Prop :=
  ∀ t c, s.tag hb a x = some (a,t,c) →
    ((P a).successes t c).Together (fun j => x (R.block a j)) (fun j => y (R.block a j))

def child := s.next hb (fun i t c => ((P i).successes t c).select)

theorem preserve (hz : s.zero a = (P a).zero)
    (prev : s.prev a x = s.prev a y)
    (endpoints : tau hb l (s.tree a) x = tau hb l (s.tree a) y)
    (link : s.compatible hb P a x y) :
    ((s.row hb).W a x ↔ (s.row hb).W a y) ∧ s.child hb P a x = s.child hb P a y := by
  have tagEq : s.tag hb a x = s.tag hb a y := by rw [tag,tag,prev,endpoints]
  constructor
  · change ((s.prev a x).isSome = true ∧ ∃ t c, s.tag hb a x = some (a,t,c) ∧
        s.zero a t c (fun j => x (R.block a j))) ↔
      ((s.prev a y).isSome = true ∧ ∃ t c, s.tag hb a y = some (a,t,c) ∧
        s.zero a t c (fun j => y (R.block a j)))
    rw [prev,← tagEq,hz]
    exact and_congr_right fun _ => exists_congr fun t => exists_congr fun c =>
      and_congr_right fun h => (P a).same_zero (link t c h)
  · unfold child next
    rw [← tagEq]
    cases h : s.prev a x with
    | none =>
      have off : s.tag hb a x = none := by simp [tag,h]
      rw [off]
      rfl
    | some o =>
      have on : s.tag hb a x = some (a,tau hb l (s.tree a) x,outCarry _ s.pos o (s.index a)) :=
        by simp [tag,h]
      rw [on]
      exact (link _ _ on).same

#print axioms preserve
end Step
#print axioms Cylinders.Together.same
#print axioms Paid.same_zero
end
end Uniform2752.Reuse.Mask.LogRows
