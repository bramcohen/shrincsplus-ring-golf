import MixedChainRounds

/-! §3.4. The ordinary and absorbing bodies have different prices.
Charge the selector only on the last nine digits and pay one terminal
test per absorbing digit. Everything outside the two bodies is separate.
These are bounds on the allowances, not lower bounds on machine runs. -/

namespace Alias29.U2752.VerifyChains.Mixed
open Uniform2752.CountScreen (layer unrank unrank_ok newNX)
open Uniform2753.CountScreen (Row)
open Finset
set_option autoImplicit false

/-- 17 setup instructions and five to exit an ordinary digit. The
absorbing caller enters at the loop test and finishes with one test. -/
def plain : Charges := ⟨17,21,5⟩
def folded (select : Nat) : Charges := ⟨0,select+21,1⟩

def price (select : Nat) (r : Row) (d : r.Word) :=
  plain.total r.plain (front (r:=r) d) + (folded select).total 9 (back (r:=r) d)

def base (r : Row) := 22 * r.plain + 9 + 21 * r.target

theorem price_eq (select : Nat) {r : Row} {d : r.Word} (h : r.Valid d) :
    price select r d = base r + back (r:=r) d * select := by
  have := total h
  simp only [price, plain, folded, Charges.total, base, Nat.mul_add]
  omega

/-- If the caller supplies additional per-digit entry and exit
allowances, these terms are charged even when a digit is zero. -/
theorem with_caller (select a b c e : Nat) (r : Row) (d : r.Word) :
    Charges.total ⟨a+17, 21, 5+b⟩ r.plain (front (r:=r) d) +
      Charges.total ⟨c,select+21,1+e⟩ 9 (back (r:=r) d) =
    price select r d + r.plain*(a+b) + 9*(c+e) := by
  simp only [price, plain, folded, Charges.total, Nat.mul_add]
  omega

def bill (select : Nat) (u : Words) :=
  ∑ i : Fin 4, price select (layer i.val) (u i)

def cap (strict : Bool) (select : Nat) (i : Fin 4) :=
  base (layer i.val) + limit strict i * select

def maximum (strict : Bool) (select : Nat) := 36038 + ceiling strict * select

theorem fixed : (∑ i : Fin 4, base (layer i.val)) = 36038 ∧
    50 * 22 + 36 + 1662 * 21 = 36038 := by decide +kernel

theorem cap_sum (strict : Bool) (select : Nat) :
    (∑ i, cap strict select i) = maximum strict select := by
  simp only [cap, sum_add_distrib, fixed.1, ← sum_mul, (limits_eq strict).1, maximum]

theorem bill_eq (select : Nat) {u : Words} (h : ∀ i, (layer i.val).Valid (u i)) :
    bill select u = 36038 + rounds u * select := by
  have per (i : Fin 4) := price_eq select (h i)
  simp only [bill, per, sum_add_distrib, fixed.1, ← sum_mul, rounds]

theorem estimate {u : Words} {strict : Bool} (select : Nat) (h : Valid strict u) :
    bill select u ≤ maximum strict select := by
  rw [bill_eq select (fun i => (h i).1)]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (bound h)) _

theorem decoded (select : Nat) {i : Fin 4} {n : Nat} (hn : n < newNX i.val) :
    price select (layer i.val) (unrank (layer i.val) n) ≤ cap false select i := by
  obtain ⟨bounds, sum, _⟩ := unrank_ok i.isLt hn
  have h : (layer i.val).Valid (unrank (layer i.val) n) := ⟨bounds, sum⟩
  rw [price_eq select h]
  have small := (limits h).1
  have goal := total h
  refine Nat.add_le_add_left (Nat.mul_le_mul_right _ ?_) _
  exact le_min (by omega) small

theorem maximum_attained (strict : Bool) (select : Nat) :
    ∃ ranks : Fin 4 → Nat, (∀ i, ranks i < newNX i.val) ∧
      let u : Words := fun i => unrank (layer i.val) (ranks i)
      bill select u = maximum strict select ∧ ∀ i : Fin 4,
        (layer i.val).Covers (u i) ∧ (strict = true → (layer i.val).Screened (u i)) := by
  obtain ⟨f, hf, amount, ok⟩ := sharp strict
  refine ⟨f, hf, ?_, ok⟩
  have h (i : Fin 4) : (layer i.val).Valid (unrank (layer i.val) (f i)) := by
    obtain ⟨bounds, sum, _⟩ := unrank_ok i.isLt (hf i)
    exact ⟨bounds, sum⟩
  rw [bill_eq select h, amount]
  rfl

/-- At two cycles per selected round and two additional instructions
per absorbing digit to initialize a cursor, the caller has 217,630
cycles left at 2,257 blocks. Setup of the table itself is separate. -/
theorem cursor :
    maximum false 2 + 2*36 = 39360 ∧
    256990 - (maximum false 2 + 2*36) = 217630 ∧
    maximum false 5 - (maximum false 2 + 2*36) = 4803 := by decide +kernel

theorem reference :
    maximum false 5 = 44163 ∧ maximum true 5 = 44093 ∧
    maximum false 2 = 39288 ∧ maximum true 2 = 39260 ∧
    256990 - maximum false 5 = 212827 ∧ 256990 - maximum false 2 = 217702 := by
  decide +kernel

#print axioms price_eq
#print axioms with_caller
#print axioms fixed
#print axioms cap_sum
#print axioms bill_eq
#print axioms estimate
#print axioms decoded
#print axioms maximum_attained
#print axioms cursor
#print axioms reference
end Alias29.U2752.VerifyChains.Mixed
