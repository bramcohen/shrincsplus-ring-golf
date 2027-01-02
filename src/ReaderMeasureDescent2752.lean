import ReaderMeasureCylinder2752

/-! From HT3 through all paid rows to the isolated owner carry.
See ReaderMeasureSpace2752. -/
namespace Uniform2752.Reuse.Mask.LogRows
open ShrincsGolf Alias29.Shortage Alias29.U2754.Images
open Short2755.Primary.RootGame.FitsCert
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 2500000
attribute [local irreducible] layoutDeep

variable {D : Finset Query} (hb : Bank.book ⊆ D) (C : Calls D)

def ownerCarry (p : P) (x : D → Ans) :=
  ((Uo₀ hb C).t p x).2

def clearAt (p : P) (x : D → Ans) :=
  ¬ (Ub₀ hb C).W p.2 x ∧ ¬ (Us₀ hb C).W p.2.2 x ∧ ¬ (Ut₀ hb C).W p.2.2.2 x

theorem clear_ownerCarry_of_rec0 (x : D → Ans) (p : P) {o : Opp 0}
    (h : rec0 hb C p.2 x = some o) :
    clearAt hb C p x ∧ ownerCarry hb C p x = outCarry 0 (by decide) o p.1 := by
  obtain ⟨suffixOn, branchClear⟩ := Step.next_some_clear hb (branch hb C) C.ht0 rfl h
  change ((suffix hb C).next hb (fun s t c => ((C.ht1 s).successes t c).select)
    p.2.2 x).isSome = true at suffixOn
  obtain ⟨o₁, suffixHit⟩ := Option.isSome_iff_exists.mp suffixOn
  obtain ⟨topOn, suffixClear⟩ := Step.next_some_clear hb (suffix hb C) C.ht1 rfl suffixHit
  change ((top hb C).next hb (fun d t c => ((C.ht2 d).successes t c).select)
    p.2.2.2 x).isSome = true at topOn
  obtain ⟨o₂, topHit⟩ := Option.isSome_iff_exists.mp topOn
  obtain ⟨_, topClear⟩ := Step.next_some_clear hb (top hb C) C.ht2 rfl topHit
  refine ⟨⟨branchClear,suffixClear,topClear⟩, ?_⟩
  change ((rec0 hb C p.2 x).map (fun o => outCarry 0 (by decide) o p.1)).getD
    ⟨0, by decide⟩ = _
  rw [h] <;> rfl

structure Replacement (x y : D → Ans) : Prop where
  endpoints : ∀ l n, l < 4 → tau hb l n x = tau hb l n y
  ht3 : (C.ht3 (tau hb 3 0 x)).Together (fun j => x j.val) (fun j => y j.val)
  ht2 : ∀ a, (top hb C).compatible hb C.ht2 a x y
  ht1 : ∀ a, (suffix hb C).compatible hb C.ht1 a x y
  ht0 : ∀ a, (branch hb C).compatible hb C.ht0 a x y
  owner : ∀ p, clearAt hb C p x →
    (C.ownerExitOne p (ownerCarry hb C p x) (fun j => x ((layoutDeep D).leaf.block p j)) ↔
     C.ownerExitOne p (ownerCarry hb C p x) (fun j => y ((layoutDeep D).leaf.block p j)))

namespace Replacement
variable {hb C} {x y : D → Ans} (r : Replacement hb C x y)
include r

theorem three : rec3 hb C x = rec3 hb C y := by
  unfold rec3
  rw [← r.endpoints 3 0 (by decide)]
  exact r.ht3.same

theorem two (a : Fin 412) :
    ((Ut₀ hb C).W a x ↔ (Ut₀ hb C).W a y) ∧
    (top hb C).child hb C.ht2 a x = (top hb C).child hb C.ht2 a y :=
  (top hb C).preserve hb C.ht2 a x y rfl r.three (r.endpoints 2 _ (by decide)) (r.ht2 a)

theorem one (a : Tail) :
    ((Us₀ hb C).W a x ↔ (Us₀ hb C).W a y) ∧
    (suffix hb C).child hb C.ht1 a x = (suffix hb C).child hb C.ht1 a y :=
  (suffix hb C).preserve hb C.ht1 a x y rfl (r.two a.2).2
    (r.endpoints 1 _ (by decide)) (r.ht1 a)

theorem zero (a : Branch) :
    ((Ub₀ hb C).W a x ↔ (Ub₀ hb C).W a y) ∧ rec0 hb C a x = rec0 hb C a y :=
  (branch hb C).preserve hb C.ht0 a x y rfl (r.one a.2).2
    (r.endpoints 0 _ (by decide)) (r.ht0 a)

theorem carry (p : P) : ownerCarry hb C p x = ownerCarry hb C p y := by
  simp only [ownerCarry,Uo₀,(r.zero p.2).2]

theorem cleared (p : P) : clearAt hb C p x ↔ clearAt hb C p y := by
  unfold clearAt
  rw [(r.zero p.2).1,(r.one p.2.2).1,(r.two p.2.2.2).1]

theorem isolated (p : P) (on : clearAt hb C p x) :
    (Uo₀ hb C).W p x ↔ (Uo₀ hb C).W p y := by
  change (¬ (p = p ∧ C.ownerExitOne p (ownerCarry hb C p x)
    (fun j => x ((layoutDeep D).leaf.block p j)))) ↔
    (¬ (p = p ∧ C.ownerExitOne p (ownerCarry hb C p y)
    (fun j => y ((layoutDeep D).leaf.block p j))))
  rw [← r.carry p,r.owner p on]

#print axioms clear_ownerCarry_of_rec0
#print axioms three
#print axioms two
#print axioms one
#print axioms zero
#print axioms carry
#print axioms cleared
#print axioms isolated
end Replacement
end
end Uniform2752.Reuse.Mask.LogRows
