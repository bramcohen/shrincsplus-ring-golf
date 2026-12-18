import PairMoment
import PairNumbers

namespace Short2755.Primary.Grid.Join.CoverageSplit.Ledger.Terminal.Cert.Pair
open Finset
noncomputable section

def column (f : ℕ → ℚ) (xs : List (ℕ × ℕ)) : ℚ :=
  (xs.map fun p => p.1 * f p.2).sum

def Histogram : Prop := ∀ f : ℕ → ℚ,
  (∑ a : Atom, ∑ b : Atom, weight a * weight b * f (countBoth a b)) =
    column f positive - column f negative

theorem columnPower (xs : List (ℕ × ℕ)) (n : ℕ) :
    column (fun k => (k : ℚ)^n) xs = hitsPow n xs := by
  induction xs with
  | nil => simp [column,hitsPow]
  | cons p ps ih =>
    unfold column hitsPow at *
    simp only [List.map_cons,List.sum_cons,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,ih]

theorem bothColumns (h : Histogram) (n : ℕ) (hn : n ≤ 27) :
    law n id = exactMean n ∧ FullGuard.second n = secondNum n / (1020:ℚ)^(n+2) := by
  refine ⟨actual n hn, ?_⟩
  rw [secondLaw,eval,h (fun k => (k : ℚ)^n),columnPower,columnPower]
  have e : hitsPow n positive = hitsPow n negative + secondNum n :=
    numeric ⟨n, by omega⟩
  rw [e,Nat.cast_add,add_sub_cancel_left,div_div,pow_add,mul_comm ((1020:ℚ)^2)]
#print axioms bothColumns
end
end Short2755.Primary.Grid.Join.CoverageSplit.Ledger.Terminal.Cert.Pair
