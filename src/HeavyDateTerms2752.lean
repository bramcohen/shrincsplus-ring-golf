import HeavyWordRoute2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

open Contacts Paths Batch MiddleBand
open _root_.Uniform2752.Heavy.Middle
open _root_.Alias29.Digest (Ticket)

namespace WordTariff

attribute [local irreducible] Finset.univ
set_option maxRecDepth 12000

abbrev InputsByDate := Fin 3 → ℕ → Bool → ℕ → ℕ → Bool → Data

def allPlans (V : InputsByDate) : Plans Entry :=
  fun k q f e j b => schedule k j (rates (V k q f e j b) k j)

structure Source (q : ℕ) where
  gate : ℕ → Bucket q → Ticket → Prop
  charge : ℕ → ℕ → Bool → Bucket q → Ticket → ℚ

variable {q : ℕ} (s : Source q) (V : InputsByDate) (k : Fin 3)

-- Specialization of FirstCover.total at 7ffe19d081 with abstract gate and charge.
def terms :=
  ∑ e ∈ endpoints false (decide (k.val = 1 ∧ q = 29)), ∑ j ∈ Ico 26 36,
    ∑ b : Bool, if (b = true → 7-k.val ≤ j+2) then
      avg fun a : Bucket q => avg fun r : Ticket =>
        if s.gate j a r ∧ atPeak k false (decide (k.val = 1 ∧ q = 29)) e a r
        then s.charge e j b a r else 0
    else 0

def ContactBound :=
  ∀ e ∈ endpoints false (extra k q), ∀ j ∈ Ico 26 36, ∀ b,
    ∀ a r, s.gate j a r → allowed (physical k q) a r →
      (∀ z, MiddleBook.test k z (physicalPath k a r j z) ≤ e) →
      routeMass k j (s.gate j) (s.charge e j b) (physicalPath k a r j) ≤
        scalarPrice k a r j (rates (exactData (V k q (extra k q) e j b)) k j)

theorem terms_le (h : ContactBound s V k) :
    W k q * terms s k ≤ row (ticks (allPlans V)) k q := by
  unfold terms row total ticks
  rw [mul_sum]
  have eq := fourth_eq (q := q) k
  rw [eq]
  refine sum_le_sum fun e he => ?_
  apply mul_le_mul_of_nonneg_left _ (W_nonneg k q)
  refine sum_le_sum fun j hj => sum_le_sum fun b _ => ?_
  have lo := (mem_Ico.mp hj).1
  rw [if_pos (show b = true → 7-k.val ≤ j+2 by omega)]
  have hv := route_bound (V k q (extra k q) e j b) k j (s.gate j) (s.charge e j b) e (h e he j hj b)
  rw [eq] at hv
  exact hv.trans (upper _ _ _ _ _)

#print axioms terms_le
end WordTariff
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
