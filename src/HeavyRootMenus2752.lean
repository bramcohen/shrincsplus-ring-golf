import HeavyContactColumn2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

variable {X : Type} [Fintype X] [DecidableEq X]

namespace Codes
variable {C : Type}

structure Scheme (X C : Type) where
  sites : C → Finset X
  wt : C → ℚ
  nn : ∀ c, 0 ≤ wt c

variable (s : Scheme X C)

structure Menu where
  root : Root X
  picks : Finset C
  full : ∀ U, root.coeff U = ∑ c ∈ picks with s.sites c = U, s.wt c

theorem regroup (m : Menu s) (F : Finset X → ℚ) :
    (∑ U, m.root.coeff U * F U) = ∑ c ∈ m.picks, s.wt c * F (s.sites c) := by
  rw [← sum_fiberwise_of_maps_to (s := m.picks) (t := (univ : Finset (Finset X)))
    (g := s.sites) (fun _ _ => mem_univ _)]
  refine sum_congr rfl fun U _ => ?_
  rw [m.full,sum_mul]
  exact sum_congr rfl fun c hc => by rw [(mem_filter.mp hc).2]

def cons (p : C × List C) := p.1 :: p.2

theorem cons_inj : Function.Injective (cons (C:=C)) := by
  rintro ⟨a,l⟩ ⟨b,r⟩ h
  obtain ⟨rfl,rfl⟩ := List.cons.inj h
  rfl

def choices : List (Menu s) → Finset (List C)
  | [] => {[]}
  | m :: ms => (m.picks ×ˢ choices ms).image cons

theorem choices_sum (m : Menu s) (ms : List (Menu s)) (F : List C → ℚ) :
    (∑ l ∈ choices s (m :: ms), F l) =
      ∑ c ∈ m.picks, ∑ l ∈ choices s ms, F (c :: l) := by
  rw [choices,sum_image cons_inj.injOn,sum_product] <;> rfl

def factor (l : List C) := (l.map s.wt).prod

theorem factor_nn (l : List C) : 0 ≤ factor s l := by
  induction l with
  | nil => exact zero_le_one
  | cons c l ih => exact mul_nonneg (s.nn c) ih
end Codes

#print axioms Codes.regroup
#print axioms Codes.cons_inj
#print axioms Codes.choices_sum
#print axioms Codes.factor_nn
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
