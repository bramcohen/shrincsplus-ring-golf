import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
namespace Uniform2754.Compiler.Exchange
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 900000
variable {C Y : Type} [DecidableEq C] {n : ℕ}
abbrev State (C Y : Type) (n : ℕ) := (C → Y) × (Fin n → Y)
structure Schedule (C Y : Type) (n : ℕ) where
 key : (Fin n → Y) → Fin n → Option C
 before : ∀ d e i, (∀ j, j.val < i.val → d j = e j) → key d i = key e i
 distinct : ∀ d i j k, key d i = some k → key d j = some k → i = j
variable (p : Schedule C Y n) (i : Fin n) (z : State C Y n)
end
end Uniform2754.Compiler.Exchange
