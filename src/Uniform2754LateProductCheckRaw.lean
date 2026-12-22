import Uniform2754LateProductRatesRaw
import Uniform2754LateProductBanks
import Uniform2754LateProductData
import Mathlib.Data.Nat.Choose.Basic

namespace Uniform2754.LateProduct

abbrev Witness := ℕ → Bool → ℕ

def costAt (C : Witness) (b : ℕ) (i : Bool) (k : ℕ) :=
  Digits.get (2^768) (C b i) k

def bankOK (a : Params) :=
  2^22 ≤ a.X ∧ 2^22 ≤ a.Y ∧ 2^22 ≤ a.Z ∧ 2^22 ≤ a.P ∧ 2^22 ≤ a.Q ∧ 2^22 ≤ a.R

instance (a : Params) : Decidable (bankOK a) := by unfold bankOK; infer_instance

def accepts (p : Rates) (d cap : ℕ) (source : Option ℕ) : Bool :=
  match source with
  | none => false
  | some w => match withSlots p d w with
    | none => false
    | some v => decide (v+1 ≤ cap)

def startOK (cap : ℕ) (source : Option ℕ) : Bool :=
  match source with
  | none => false
  | some w => decide (Digits.get (2^768) w 0 + 1 ≤ cap)

def addCells (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => addCells f k + f k

def totalCost (n u : ℕ) (C : Witness) :=
  addCells (fun k => n.choose k * ((u-1)^(n-k) * costAt C 0 false k)) (n+1)

def priceOK (n u c : ℕ) (C : Witness) :=
  totalCost n u C ≤ (price n u c + 1) * (u^n * 2^20)

instance (n u c : ℕ) (C : Witness) : Decidable (priceOK n u c C) :=
  by unfold priceOK; infer_instance

end Uniform2754.LateProduct
