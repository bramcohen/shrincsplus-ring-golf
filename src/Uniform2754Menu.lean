import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
namespace Uniform2754.Menu
open Finset
set_option maxHeartbeats 900000
variable {ι α : Type} [DecidableEq α]
abbrev Quarter := Fin 5
abbrev Half := Quarter × Quarter
structure Site (ι α : Type) where
 seen : Finset ι
 selected : ι
 mem : selected ∈ seen
 val : ℕ → ι → α
 step : ℕ → α → α
 chain : ∀ d < 7, ∀ i ∈ seen, val d i = step d (val (d+1) i)
 clean : ∀ i ∈ seen, ∀ j ∈ seen, val 0 i = val 0 j → i = j
namespace Site
variable (a : Site ι α)
omit [DecidableEq α] in
def rivals (d : ℕ) : Finset α := (a.seen.image (a.val d)).erase (a.val d a.selected)
variable [DecidableEq ι]
def rename (k : ι) (r : α) (v : ι → α) : ι → α := fun i => if i = k then r else v i
omit [DecidableEq α] in
end Site
def m : ℚ := (((2^64 + 130) / 131 : ℕ) : ℚ) / 2^185
def f : ℚ := 1 / 2^128
def c : ℚ := (256/131 + 1/2^51)*f
abbrev Answer := Fin (2^256)
abbrev Label := Fin (2^121) × Fin 131
abbrev Extra := Fin (2^64) × Fin 128 × Fin ((2^64 + 130) / 131)
def label (x : Answer) : Label :=
 (⟨x.val % 2^121, Nat.mod_lt _ (by decide)⟩,
  ⟨x.val / 2^128 % 2^64 % 131, Nat.mod_lt _ (by decide)⟩)
def extra (x : Answer) : Extra :=
 (⟨x.val / 2^192, by have := x.isLt; omega⟩,
  ⟨x.val / 2^121 % 128, Nat.mod_lt _ (by decide)⟩,
  ⟨x.val / 2^128 % 2^64 / 131, by omega⟩)
namespace Site
variable {κ : Type} [DecidableEq ι] [DecidableEq κ]
end Site
end Uniform2754.Menu
