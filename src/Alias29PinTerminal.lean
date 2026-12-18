import Alias29PinEnds
import Alias29PinHalfRoutes
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial
open Contacts Cover Paired Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
variable {H : Type} {a : H → Path} {w : Path} {r : Ranks H}
abbrev Rows (H : Type) := Fin 8 → List (Mark H)
abbrev Slot (l : Rows H) := Σ i, Fin (l i).length
def item (l : Rows H) (x : Slot l) := (l x.1).get x.2
def exactRows (a : H → Path) (w : Path) (r : Ranks H) (l : Rows H) :=
  ∀ i, (covered w a r (36+i.val) ∧ l i=[]) ∨
    (¬covered w a r (36+i.val) ∧ lastHalf a w i (l i))
theorem visitRows (e : ∀ i : Fin 8, Joined (paths a) (45-(36+i.val)) (36+i.val+1) (Sibling w (36+i.val)) ∨
    covered w a r (36+i.val)) : ∃ l, exactRows a w r l := by
  have m (i : Fin 8) : ∃ xs, (covered w a r (36+i.val) ∧ xs=[]) ∨
      (¬covered w a r (36+i.val) ∧ lastHalf a w i xs) := by
    by_cases h : covered w a r (36+i.val)
    · exact ⟨[],.inl ⟨h,rfl⟩⟩
    obtain ⟨xs,u⟩ := lastCover (i:=i) (e i) h
    exact ⟨xs,.inr ⟨h,u⟩⟩
  choose l h using m
  exact ⟨l,h⟩
variable {l : Rows H}
theorem exactRows.active (e : exactRows a w r l) (x : Slot l) : lastHalf a w x.1 (l x.1) :=
  ((e x.1).resolve_left fun h => by have v := x.2.isLt;simp [h.2] at v).2
theorem exactRows.keys (e : exactRows a w r l) :
    Function.Injective (fun x : Slot l => (item l x).key) := by
  rintro ⟨i,x⟩ ⟨j,y⟩ h
  have m := e.active ⟨i,x⟩
  by_cases eq : i=j
  · subst j
    exact congrArg (Sigma.mk i) (lastInj m (show ((l i).get x).key=((l i).get y).key from h))
  exact (lastSeparate m (e.active ⟨j,y⟩) eq (List.get_mem _ x) (List.get_mem _ y) h).elim
theorem exactRows.bound [Fintype H] (e : exactRows a w r l) :
    ∑ i, (l i).length ≤ Fintype.card H := by
  simpa [Slot,Fintype.card_sigma] using Fintype.card_le_of_injective _ e.keys
theorem exactRows.free (e : exactRows a w r l) (x : Slot l) :
    (∀ j < 8, event (a (item l x).key) w (36+j)=.silent) ∧
    (∀ u v, ¬GuardT (endAt (a (item l x).key) u) (endAt w v)) := by
  have m := lastMark (e.active x) (List.get_mem _ x.2)
  exact ⟨lastSilent m x.1.isLt,lastGuard m x.1.isLt⟩
#print axioms exactRows.bound
#print axioms exactRows.free
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial
