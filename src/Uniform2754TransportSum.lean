import Uniform2754TransportPay
namespace Uniform2754.Menu.Transport
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 550
variable {I D S : Type} [Fintype D] [DecidableEq D]
abbrev Table := Cell → Answer
structure Slice (D I S : Type) [Fintype D] [DecidableEq D] where
 t : Prefix D I S
 anchor : D → Label
 good : anchor ∈ box t.excluded
 table : (D → Label) → Table
 hidden : Read I → Bool
 tag : Read I → Label ⊕ D
 fixed : List Label
 layout : ((t.trace anchor).2.map tag).Perm
  (fixed.map Sum.inl ++ (univ : Finset D).toList.map Sum.inr)
 matchAt : ∀ x ∈ box t.excluded, ∀ i ∈ (t.trace anchor).2,
  label (table x (t.cell x i)) = evalTag x (tag i)
 visibleAt : ∀ x ∈ box t.excluded, ∀ i ∈ (t.trace anchor).2,
  t.visible x i = output hidden i (evalTag x (tag i))
namespace Slice
variable (z : Slice D I S)
variable {Ω : Type} [Fintype Ω]
end Slice
end
end Uniform2754.Menu.Transport
