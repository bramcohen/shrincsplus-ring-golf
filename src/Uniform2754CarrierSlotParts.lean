import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Each visit contributes two stamp buckets. A part records their
sizes and the two fees before the permutation factors are removed. -/
namespace Uniform2754.CarrierSlot
noncomputable section

abbrev Sizes := List (Bool × ℕ)
abbrev Layout := Option (ℕ × ℕ × ℕ × ℕ × List ℕ)

structure Rate where
  now : Bool
  used : ℚ
  plain : ℚ
deriving DecidableEq

structure Part where
  rate : Rate
  yes : ℕ
  no : ℕ
deriving DecidableEq

def Part.sizes (p : Part) : Sizes := [(p.rate.now,p.yes),(p.rate.now,p.no)]
def Part.marks (p : Part) := p.yes+p.no
def Part.early (p : Part) := if p.rate.now then p.marks else 0
def Part.price (p : Part) :=
  (p.rate.used^p.yes * p.rate.plain^p.no) / (p.yes.factorial * (p.no.factorial : ℚ))

def sizes (ps : List Part) := ps.flatMap Part.sizes
def marks (ps : List Part) := (ps.map Part.marks).sum
def early (ps : List Part) := (ps.map Part.early).sum
def returns (ps : List Part) := (ps.map Part.yes).sum
def price (ps : List Part) := (ps.map Part.price).prod

theorem counts_append (xs ys : List Part) :
    marks (xs++ys) = marks xs + marks ys ∧ early (xs++ys) = early xs + early ys ∧
    returns (xs++ys) = returns xs + returns ys ∧ price (xs++ys) = price xs * price ys := by
  simp [marks,early,returns,price]

theorem early_le (ps : List Part) : early ps ≤ marks ps := by
  induction ps with
  | nil => exact le_rfl
  | cons p ps ih =>
    change p.early + early ps ≤ p.marks + marks ps
    exact Nat.add_le_add (by unfold Part.early; split <;> omega) ih

theorem returns_le (ps : List Part) : returns ps ≤ marks ps := by
  induction ps with
  | nil => exact le_rfl
  | cons p ps ih =>
    change p.yes + returns ps ≤ p.marks + marks ps
    exact Nat.add_le_add (Nat.le_add_right _ _) ih

structure Entry where
  layout : Layout
  parts : List Part
  ticket : ℚ
deriving DecidableEq

def Entry.price (x : Entry) := x.ticket * CarrierSlot.price x.parts
def rowParts (xs : List Entry) := xs.flatMap Entry.parts
def rowPrice (xs : List Entry) := (xs.map Entry.price).prod
def word (xs : List Entry) := (xs.map Entry.layout,sizes (rowParts xs))
def index (xs : List Entry) :=
  let ps := rowParts xs
  (marks ps,early ps,returns ps)

theorem row_price (xs : List Entry) :
    rowPrice xs = (xs.map Entry.ticket).prod * price (rowParts xs) := by
  induction xs with
  | nil => simp [rowPrice,rowParts,price]
  | cons x xs ih =>
    change x.price * rowPrice xs = (x.ticket * (xs.map Entry.ticket).prod) *
      price (x.parts ++ rowParts xs)
    rw [ih,(counts_append _ _).2.2.2,Entry.price]
    ring

theorem index_cons (x : Entry) (xs : List Entry) :
    index (x::xs) = (marks x.parts + (index xs).1,early x.parts + (index xs).2.1,
      returns x.parts + (index xs).2.2) := by
  simp [index,rowParts,marks,early,returns]

#print axioms row_price
#print axioms index_cons
end
end Uniform2754.CarrierSlot
