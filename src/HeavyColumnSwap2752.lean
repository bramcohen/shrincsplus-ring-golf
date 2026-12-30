import Alias29ContactsScale

namespace Uniform2752.Heavy.Middle
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace GuardPower.Exchange

open _root_.Short2755.Primary.RootGame.Alias29
open Contacts PhysicalRanks Reentry
open _root_.Alias29.Digest (Ticket)
set_option maxRecDepth 14000

variable {I J C : Type} (e : J ↪ I)

def put (x : I → C) (y : J → C) (i : I) :=
  if h : ∃ j, e j = i then y h.choose else x i

theorem placed (x : I → C) (y : J → C) (j : J) :
    put e x y (e j) = y j := by
  have h : ∃ a, e a = e j := ⟨j,rfl⟩
  rw [put,dif_pos h,e.injective h.choose_spec]

theorem untouched (x : I → C) (y : J → C) (i : I) (h : ∀ j, e j ≠ i) :
    put e x y i = x i := dif_neg (not_exists.mpr h)

def trade (v : (I → C) × (J → C)) := (put e v.1 v.2, v.1 ∘ e)

theorem twice : Function.Involutive (trade (C:=C) e) := by
  rintro ⟨x,y⟩
  refine Prod.ext ?_ (funext (placed e x y))
  funext i
  by_cases h : ∃ j, e j = i
  · obtain ⟨j,rfl⟩ := h
    exact placed e (put e x y) (x ∘ e) j
  change put e (put e x y) (x ∘ e) i = _
  rw [untouched _ _ _ _ (not_exists.mp h),untouched _ _ _ _ (not_exists.mp h)]

def exchange : (I → C) × (J → C) ≃ (I → C) × (J → C) :=
  ⟨trade e,trade e,twice e,twice e⟩

#print axioms placed
#print axioms untouched
#print axioms twice
end GuardPower.Exchange
end
end Uniform2752.Heavy.Middle
