import Uniform2754CallsSearch
import Uniform2754Shortage
import Alias29PortCaps

/-! Statement and proofs; built by the lead before landing.

Tree facts of the priced layer-0 tree `P16 := Uniform2754.Calls.shape .w16`, the tree whose list prices enter
`Uniform2754.Shortage.bill 16` (`Uniform2754Search.lean:21` `Owner.shape4`, `Uniform2754CallsSearch.lean:15`
`Calls.shape`, `Uniform2754Shortage.lean:14-36` the shortage rows). These are the layer-0 inputs of the point
twins: none of them depends on the scan count `K`.

* `shape_eq`: `Calls.shape .w16 = Owner.shape4` (definitional unfolding, `rfl`; the two names denote one term).
* `wf`: `Shp.WF` of the tree, by the kernel check `Caps.wfb` and `ShrincsGolfCandidate.Match.Caps.wfb_sound` (the same route as
  `Alias29.Shortage.checked` for `tr i`; `WF` itself is a `Prop` without a `Decidable` instance, so the Boolean
  check `wfb` is the kernel-evaluated statement).
* `balAt`: `BalAt π res Owner.shape4` from the balance of the residues at the widths `0, 7, 8, 9` (given as the
  hypothesis `∀ b ≤ 9, Bal ..` that `Owner.price4` and `Calls.weighted` already take); `BalAt` mentions `π` and
  `res`, so it cannot be a closed `decide`.
* `cap_eq`: `Owner.shape4.cap = 722181` (the root list length; the true value equals the figure asked for).
* `spine_eq`, `joins_eq`: the left spine (bits and list length per node, root first, then the two leaf levels
  below the owner) and the list of joins `(bits, child cap, own cap)`:
  `(7,9667,722181), (9,2319,9667), (9,1183,2319), (8,616,1183), (0,25,616), (0,5,25)`.
  `profile_eq`: the `Shortage.profile 16` rows in the same order.
* `joins_short`: the four weighted joins with a nonzero bit width carry the bounds of `Uniform2754.Shortage`
  (`root`, `first`, `second`, `owner16`), in the form `short b m n ≤ ..` with `n` the parent cap; `zero_joins`: the
  two zero-width joins carry no shortage (`Shortage.zero`).

Constants that stay literals: the list lengths `722181, 9667, 2319, 1183, 616, 25, 5` and the bit widths
`7, 9, 9, 8, 0, 0` (tree data of the 2,754 line; no function of the scan count).

Named hypotheses: none (`balAt` takes the residue-balance hypothesis `bal` as an ordinary argument, as
`Owner.price4` does).

Joint satisfiability: all statements are closed facts about one fixed tree, and `bal` holds for the uniform
residue map `res b := fun n => ..` of any hash with `2 ^ b` equally likely values for `b ≤ 9`.
-/
set_option autoImplicit false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000000

namespace Uniform2752.PricedShape
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Shp

/-- The left spine of a shape: bits and list length of each join, then the leaf list. -/
def spine : Shp → List (ℕ × ℕ)
  | .tip r => [(0, r)]
  | .join b n l _ => (b, n) :: spine l

/-- The joins along the left spine: bits, child list length, own list length. -/
def joins : Shp → List (ℕ × ℕ × ℕ)
  | .tip _ => []
  | .join b n l _ => (b, l.cap, n) :: joins l

theorem shape_eq : Uniform2754.Calls.shape .w16 = Uniform2754.Owner.shape4 := rfl

theorem wf : (Uniform2754.Calls.shape .w16).WF :=
  ShrincsGolfCandidate.Match.Caps.wfb_sound _ (by decide +kernel)

theorem cap_eq : (Uniform2754.Calls.shape .w16).cap = 722181 := by
  decide +kernel

theorem spine_eq : spine (Uniform2754.Calls.shape .w16) =
    [(7, 722181), (9, 9667), (9, 2319), (8, 1183), (0, 616), (0, 25), (0, 5)] := by
  decide +kernel

theorem joins_eq : joins (Uniform2754.Calls.shape .w16) =
    [(7, 9667, 722181), (9, 2319, 9667), (9, 1183, 2319), (8, 616, 1183), (0, 25, 616), (0, 5, 25)] := by
  decide +kernel

theorem profile_eq : Uniform2754.Shortage.profile 16 =
    [(7, 9667), (9, 2319), (9, 1183), (8, 616), (0, 25), (0, 5)] := by
  decide +kernel

theorem balAt {N V : Type} [Fintype N] [DecidableEq N] [Fintype V] [DecidableEq V]
    (π : V → N) (res : ∀ b, N → Fin (2 ^ b))
    (bal : ∀ b ≤ 9, Bal fun v => res b (π v)) :
    BalAt π res (Uniform2754.Calls.shape .w16) := by
  have h0 := bal 0 (by decide)
  have o : BalAt π res (Uniform2754.Owner.ownerShape 4) :=
    ⟨h0, ⟨h0, trivial, trivial⟩, ⟨h0, trivial, trivial⟩⟩
  have a8 : BalAt π res (Uniform2754.Owner.branch 8 1183 (Uniform2754.Owner.ownerShape 4)) :=
    ⟨bal 8 (by decide), o, o⟩
  have a9 : BalAt π res
      (Uniform2754.Owner.branch 9 2319 (Uniform2754.Owner.branch 8 1183 (Uniform2754.Owner.ownerShape 4))) :=
    ⟨bal 9 (by decide), a8, a8⟩
  have a9' : BalAt π res (Uniform2754.Owner.branch 9 9667
      (Uniform2754.Owner.branch 9 2319 (Uniform2754.Owner.branch 8 1183 (Uniform2754.Owner.ownerShape 4)))) :=
    ⟨bal 9 (by decide), a9, a9⟩
  exact ⟨bal 7 (by decide), a9', a9'⟩

theorem joins_short :
    Uniform2754.Shortage.short 7 9667 722181 ≤ 1023 / 2 ^ 46 ∧
    Uniform2754.Shortage.short 9 2319 9667 ≤ 1023 / 2 ^ 46 ∧
    Uniform2754.Shortage.short 9 1183 2319 ≤ 1023 / 2 ^ 46 ∧
    Uniform2754.Shortage.short 8 616 1183 ≤ 1023 / 2 ^ 44 :=
  ⟨Uniform2754.Shortage.root, Uniform2754.Shortage.first, Uniform2754.Shortage.second,
    Uniform2754.Shortage.owner16⟩

theorem zero_joins :
    Uniform2754.Shortage.short 0 25 616 = 0 ∧ Uniform2754.Shortage.short 0 5 25 = 0 :=
  ⟨Uniform2754.Shortage.zero 25 616 (by decide), Uniform2754.Shortage.zero 5 25 (by decide)⟩

#print axioms shape_eq
#print axioms wf
#print axioms cap_eq
#print axioms spine_eq
#print axioms joins_eq
#print axioms profile_eq
#print axioms balAt
#print axioms joins_short
#print axioms zero_joins
end Uniform2752.PricedShape
