import Uniform2754CarrierRanked

/-! Partition the menus into independently checked parts. Each part
can use its own radix and pays only the restored charge. -/
namespace Uniform2754.CarrierDerivative.Ranked
open Finset
noncomputable section

def amount (H j : ℕ) (rs : List Ranked) :=
  (H.factorial : ℚ) * 256^H * (∑ v ∈ range (j+1), cost H v (j-v) rs)

theorem cost_append (H v y : ℕ) (rs ss : List Ranked) :
    cost H v y (rs ++ ss) = cost H v y rs + cost H v y ss := by
  induction rs with
  | nil => simp [cost]
  | cons r rs ih => rw [List.cons_append,cost,cost,ih,add_assoc]

theorem amount_append (H j : ℕ) (rs ss : List Ranked) :
    amount H j (rs ++ ss) = amount H j rs + amount H j ss := by
  simp only [amount,cost_append,sum_add_distrib,mul_add]

structure Bill (H n : ℕ) where
  entries : List Ranked
  price : ℕ → ℕ
  paid : ∀ j, j < n → amount H j entries ≤ price j

def bill (H n B : ℕ) (rs : List Ranked) (q : ℕ → ℕ)
    (hn : n ≤ H+1)
    (guard : every (fun v => decide (run 1 v rs < B)) n = true)
    (ok : testRow H B n (fun v => run B v rs) q = true) : Bill H n :=
  ⟨rs,q,fun j hj => bound (B:=B) rs (by omega)
    (fun v hv => of_decide_eq_true (every_true _ guard v (by omega))) (row_valid ok j hj)⟩

variable {H n : ℕ}

def prices (j : ℕ) : List (Bill H n) → ℕ
  | [] => 0
  | c::cs => c.price j + prices j cs

theorem paid_sum (cs : List (Bill H n)) (j : ℕ) (hj : j < n) :
    amount H j (cs.flatMap Bill.entries) ≤ prices j cs := by
  induction cs with
  | nil => simp [amount,cost,prices]
  | cons c cs ih =>
    rw [List.flatMap_cons,amount_append,prices,Nat.cast_add]
    exact add_le_add (c.paid j hj) ih

theorem paid_all (cs : List (Bill H n)) (q : ℕ → ℕ)
    (ok : every (fun j => decide (prices j cs ≤ q j)) n = true)
    (j : ℕ) (hj : j < n) : amount H j (cs.flatMap Bill.entries) ≤ q j :=
  (paid_sum cs j hj).trans (Nat.cast_le.mpr (of_decide_eq_true (every_true _ ok j hj)))

#print axioms paid_all
#print axioms bill
end
end Uniform2754.CarrierDerivative.Ranked
