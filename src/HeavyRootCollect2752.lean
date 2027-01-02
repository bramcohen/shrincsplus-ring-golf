import HeavyRootMenus2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

variable {X : Type} [Fintype X] [DecidableEq X]

namespace Codes
variable {C : Type}

variable (s : Scheme X C) (E : X → X → Prop)

def insertSites (U : Finset X) (F : Finset X → ℚ) (A : Finset X) :=
  if Disjoint A U ∧ outward E U (A ∪ U) then F (A ∪ U) else 0

def collect : List C → Option (Finset X)
  | [] => some ∅
  | c :: l => (collect l).bind fun A =>
      if Disjoint A (s.sites c) ∧ outward E (s.sites c) (A ∪ s.sites c)
      then some (A ∪ s.sites c) else none

def value (F : Finset X → ℚ) (l : List C) := (collect s E l).elim 0 F

theorem value_cons (F : Finset X → ℚ) (c : C) (l : List C) :
    value s E F (c :: l) = value s E (insertSites E (s.sites c) F) l := by
  unfold value
  rw [collect]
  cases collect s E l with
  | none => rfl
  | some A =>
    by_cases h : Disjoint A (s.sites c) ∧ outward E (s.sites c) (A ∪ s.sites c) <;>
      simp [insertSites,h]

theorem expansion (ms : List (Menu s)) (F : Finset X → ℚ) :
    integrate E (ms.map Menu.root) F =
      ∑ l ∈ choices s ms, factor s l * value s E F l := by
  induction ms generalizing F with
  | nil => simp [integrate,choices,factor,value,collect]
  | cons m ms ih =>
    rw [List.map_cons,integrate]
    change (∑ U, m.root.coeff U * integrate E (ms.map Menu.root) (insertSites E U F)) = _
    rw [regroup s m (fun U =>
      integrate E (ms.map Menu.root) (insertSites E U F)),choices_sum]
    refine sum_congr rfl fun c _ => ?_
    rw [ih,mul_sum]
    refine sum_congr rfl fun l _ => ?_
    rw [value_cons,← mul_assoc] <;> rfl
end Codes

#print axioms Codes.value_cons
#print axioms Codes.expansion
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
