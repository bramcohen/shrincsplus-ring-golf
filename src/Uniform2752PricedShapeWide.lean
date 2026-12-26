import Uniform2754CallsSearch
import Uniform2754Shortage
import Alias29PortCaps

/-! Statement and proofs; built by the lead before landing.

Tree facts of the priced layer-0 trees `Uniform2754.Calls.shape .w32` (= `Owner.shape5`) and
`Uniform2754.Calls.shape .w64` (= `Owner.shape6`), the widths 32 and 64 of the facts that
`Uniform2752PricedShape.lean` states for `.w16` (`Uniform2754Search.lean:37` `shape5`, `:54` `shape6`,
`Uniform2754CallsSearch.lean:15` `Calls.shape`, `Uniform2754Owner.lean:137-143` `mHalfCap`, `ownerCap`, `ownerShape`,
`Uniform2754Shortage.lean:13-43` the shortage rows, `:46-50` `profile`). None of them depends on the scan count `K`.

* `shape_eq32`, `shape_eq64`: `Calls.shape .w32 = Owner.shape5`, `Calls.shape .w64 = Owner.shape6` (`rfl`).
* `wf32`, `wf64`: `Shp.WF`, by the kernel check `Caps.wfb` and `ShrincsGolfCandidate.Match.Caps.wfb_sound`.
* `cap_eq32`, `cap_eq64`: the root list length is `722181` for both (true value read from the definitions: the
  outermost `branch 7 722181`).
* `spine_eq32/64`, `joins_eq32/64`, `profile_eq32/64`: the left spine (bits and list length per node), the joins
  `(bits, child cap, own cap)` and the `Shortage.profile 32/64` rows. Width 32 joins:
  `(7,9667,722181), (9,2319,9667), (9,1183,2319), (4,162,1183), (8,274,162), (0,17,274), (0,5,17)`.
  Width 64 joins: `(7,9667,722181), (9,2319,9667), (9,1183,2319), (4,162,1183), (4,77,162), (8,211,77),
  (0,15,211), (0,5,15)`. The owner subtree caps are `ownerCap 5 = 274`, `mHalfCap 5 = 17` (width 32) and
  `ownerCap 6 = 211`, `mHalfCap 6 = 15` (width 64).
* `balAt32`, `balAt64`: `BalAt π res` of the tree from the residue balance at the widths `0, 4, 7, 8, 9` (the
  hypothesis `∀ b ≤ 9, Bal ..` that `Owner.price5`, `Owner.price6` take).
* `joins_short32`, `joins_short64`: the weighted joins with nonzero bit width carry the bounds of
  `Uniform2754.Shortage`: width 32 uses `root`, `first`, `second`, `third`, `owner32`; width 64 uses `root`,
  `first`, `second`, `third`, `fourth`, `owner64`. `zero_joins32/64`: the two zero-width joins carry no shortage
  (`Shortage.zero`, side condition `n ≤ m*m` by `decide`).

Constants that stay literals: all list lengths (`722181, 9667, 2319, 1183, 162, 274, 17, 77, 211, 15, 5`) and bit
widths (`7, 9, 9, 4, 8, 0, 0` and `7, 9, 9, 4, 4, 8, 0, 0`), tree data of the 2,754 line; no function of `K`.

Named hypotheses: none (`balAt32`, `balAt64` take the residue-balance hypothesis `bal` as an ordinary argument, as
`Owner.price5` and `Owner.price6` do).

Joint satisfiability: all statements are closed facts about two fixed trees, and `bal` holds for the uniform residue
map of any hash with `2 ^ b` equally likely values for `b ≤ 9`.
-/
set_option autoImplicit false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000000

namespace Uniform2752.PricedShapeWide
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Shp

/-- The left spine of a shape: bits and list length of each join, then the leaf list. -/
def spine : Shp → List (ℕ × ℕ)
  | .tip r => [(0, r)]
  | .join b n l _ => (b, n) :: spine l

/-- The joins along the left spine: bits, child list length, own list length. -/
def joins : Shp → List (ℕ × ℕ × ℕ)
  | .tip _ => []
  | .join b n l _ => (b, l.cap, n) :: joins l

/-! ### Width 32 -/

theorem shape_eq32 : Uniform2754.Calls.shape .w32 = Uniform2754.Owner.shape5 := rfl

theorem wf32 : (Uniform2754.Calls.shape .w32).WF :=
  ShrincsGolfCandidate.Match.Caps.wfb_sound _ (by decide +kernel)

theorem cap_eq32 : (Uniform2754.Calls.shape .w32).cap = 722181 := by
  decide +kernel

theorem spine_eq32 : spine (Uniform2754.Calls.shape .w32) =
    [(7, 722181), (9, 9667), (9, 2319), (4, 1183), (8, 162), (0, 274), (0, 17), (0, 5)] := by
  decide +kernel

theorem joins_eq32 : joins (Uniform2754.Calls.shape .w32) =
    [(7, 9667, 722181), (9, 2319, 9667), (9, 1183, 2319), (4, 162, 1183), (8, 274, 162),
      (0, 17, 274), (0, 5, 17)] := by
  decide +kernel

theorem profile_eq32 : Uniform2754.Shortage.profile 32 =
    [(7, 9667), (9, 2319), (9, 1183), (4, 162), (8, 274), (0, 17), (0, 5)] := by
  decide +kernel

theorem balAt32 {N V : Type} [Fintype N] [DecidableEq N] [Fintype V] [DecidableEq V]
    (π : V → N) (res : ∀ b, N → Fin (2 ^ b))
    (bal : ∀ b ≤ 9, Bal fun v => res b (π v)) :
    BalAt π res (Uniform2754.Calls.shape .w32) := by
  have h0 := bal 0 (by decide)
  have o : BalAt π res (Uniform2754.Owner.ownerShape 5) :=
    ⟨h0, ⟨h0, trivial, trivial⟩, ⟨h0, trivial, trivial⟩⟩
  have br : ∀ (b n : ℕ) (s : Shp), b ≤ 9 → BalAt π res s →
      BalAt π res (Uniform2754.Owner.branch b n s) :=
    fun b n s hb h => ⟨bal b hb, h, h⟩
  exact br 7 722181 _ (by decide) (br 9 9667 _ (by decide) (br 9 2319 _ (by decide)
    (br 4 1183 _ (by decide) (br 8 162 _ (by decide) o))))

theorem joins_short32 :
    Uniform2754.Shortage.short 7 9667 722181 ≤ 1023 / 2 ^ 46 ∧
    Uniform2754.Shortage.short 9 2319 9667 ≤ 1023 / 2 ^ 46 ∧
    Uniform2754.Shortage.short 9 1183 2319 ≤ 1023 / 2 ^ 46 ∧
    Uniform2754.Shortage.short 4 162 1183 ≤ 1023 / 2 ^ 46 ∧
    Uniform2754.Shortage.short 8 274 162 ≤ 1023 / 2 ^ 49 :=
  ⟨Uniform2754.Shortage.root, Uniform2754.Shortage.first, Uniform2754.Shortage.second,
    Uniform2754.Shortage.third, Uniform2754.Shortage.owner32⟩

theorem zero_joins32 :
    Uniform2754.Shortage.short 0 17 274 = 0 ∧ Uniform2754.Shortage.short 0 5 17 = 0 :=
  ⟨Uniform2754.Shortage.zero 17 274 (by decide), Uniform2754.Shortage.zero 5 17 (by decide)⟩

/-! ### Width 64 -/

theorem shape_eq64 : Uniform2754.Calls.shape .w64 = Uniform2754.Owner.shape6 := rfl

theorem wf64 : (Uniform2754.Calls.shape .w64).WF :=
  ShrincsGolfCandidate.Match.Caps.wfb_sound _ (by decide +kernel)

theorem cap_eq64 : (Uniform2754.Calls.shape .w64).cap = 722181 := by
  decide +kernel

theorem spine_eq64 : spine (Uniform2754.Calls.shape .w64) =
    [(7, 722181), (9, 9667), (9, 2319), (4, 1183), (4, 162), (8, 77), (0, 211), (0, 15), (0, 5)] := by
  decide +kernel

theorem joins_eq64 : joins (Uniform2754.Calls.shape .w64) =
    [(7, 9667, 722181), (9, 2319, 9667), (9, 1183, 2319), (4, 162, 1183), (4, 77, 162),
      (8, 211, 77), (0, 15, 211), (0, 5, 15)] := by
  decide +kernel

theorem profile_eq64 : Uniform2754.Shortage.profile 64 =
    [(7, 9667), (9, 2319), (9, 1183), (4, 162), (4, 77), (8, 211), (0, 15), (0, 5)] := by
  decide +kernel

theorem balAt64 {N V : Type} [Fintype N] [DecidableEq N] [Fintype V] [DecidableEq V]
    (π : V → N) (res : ∀ b, N → Fin (2 ^ b))
    (bal : ∀ b ≤ 9, Bal fun v => res b (π v)) :
    BalAt π res (Uniform2754.Calls.shape .w64) := by
  have h0 := bal 0 (by decide)
  have o : BalAt π res (Uniform2754.Owner.ownerShape 6) :=
    ⟨h0, ⟨h0, trivial, trivial⟩, ⟨h0, trivial, trivial⟩⟩
  have br : ∀ (b n : ℕ) (s : Shp), b ≤ 9 → BalAt π res s →
      BalAt π res (Uniform2754.Owner.branch b n s) :=
    fun b n s hb h => ⟨bal b hb, h, h⟩
  exact br 7 722181 _ (by decide) (br 9 9667 _ (by decide) (br 9 2319 _ (by decide)
    (br 4 1183 _ (by decide) (br 4 162 _ (by decide) (br 8 77 _ (by decide) o)))))

theorem joins_short64 :
    Uniform2754.Shortage.short 7 9667 722181 ≤ 1023 / 2 ^ 46 ∧
    Uniform2754.Shortage.short 9 2319 9667 ≤ 1023 / 2 ^ 46 ∧
    Uniform2754.Shortage.short 9 1183 2319 ≤ 1023 / 2 ^ 46 ∧
    Uniform2754.Shortage.short 4 162 1183 ≤ 1023 / 2 ^ 46 ∧
    Uniform2754.Shortage.short 4 77 162 ≤ 1023 / 2 ^ 47 ∧
    Uniform2754.Shortage.short 8 211 77 ≤ 1023 / 2 ^ 49 :=
  ⟨Uniform2754.Shortage.root, Uniform2754.Shortage.first, Uniform2754.Shortage.second,
    Uniform2754.Shortage.third, Uniform2754.Shortage.fourth, Uniform2754.Shortage.owner64⟩

theorem zero_joins64 :
    Uniform2754.Shortage.short 0 15 211 = 0 ∧ Uniform2754.Shortage.short 0 5 15 = 0 :=
  ⟨Uniform2754.Shortage.zero 15 211 (by decide), Uniform2754.Shortage.zero 5 15 (by decide)⟩

#print axioms shape_eq32
#print axioms wf32
#print axioms cap_eq32
#print axioms spine_eq32
#print axioms joins_eq32
#print axioms profile_eq32
#print axioms balAt32
#print axioms joins_short32
#print axioms zero_joins32
#print axioms shape_eq64
#print axioms wf64
#print axioms cap_eq64
#print axioms spine_eq64
#print axioms joins_eq64
#print axioms profile_eq64
#print axioms balAt64
#print axioms joins_short64
#print axioms zero_joins64
end Uniform2752.PricedShapeWide
