import Uniform2752Profiles

/-! Statement and proofs; built by the lead before landing.

Table of reductions of the capacities of tree 1 (`profiles2752` row 1), measured against the entry
region. This module makes NO claim that the certificate allows any of these capacities; it only
records what each reduction would save.

* The limit is `4177920 = 0x58c000 - 0x190000` bytes: the entry region `[0x190000, 0x58c000)`,
  fixed by `srEntHi` in `Alias29SrShared:38` and `TabOK.eb`.
* One entry is `24` bytes.
* Level `d` of tree 1 (`h = 9`, nonce `9`) costs `2 ^ (d + 1) * 24 * max 9 (2 * cap d)` for
  `d < 8`, and `2 ^ 9 * 24 * 9` for the nonce level `d = 8`. Per unit of `cap d` the coefficient
  is `2 ^ (d + 2) * 24` bytes (while `2 * cap d ≥ 9`).
* The current sum is `4679424`, the excess `501504 = 20896 * 24`.

`cost1 caps` is `Alias29.Cycles.levels 1` with the cap function `caps.getD d 0`; `cost1_base` ties
it to `levels2752 1 entry2752`. -/

set_option autoImplicit false

namespace Uniform2752.EntryRoom

open Uniform2752.Profiles

/-- Entry bytes of tree 1 for the caps of depths `0 .. 7` given as a list. -/
def cost1 (caps : List ℕ) : ℕ :=
  Alias29.Cycles.levels 1 fun i d =>
    2 ^ (d + 1) * 24 *
      (if d + 1 = Alias29.Cycles.h i then Alias29.Cycles.nonce i
        else max (Alias29.Cycles.nonce i) (2 * caps.getD d 0))

/-- The caps of `profiles2752` row 1. -/
def base : List ℕ := [9270, 2283, 1185, 627, 344, 140, 81, 69]

/-- The limit, in bytes. -/
def limit : ℕ := 0x58c000 - 0x190000

theorem limit_eq : limit = 4177920 := by decide +kernel

theorem base_eq : ∀ d : Fin 8, base.getD d.val 0 = cap2752 1 d.val := by decide +kernel

theorem cost1_base : cost1 base = levels2752 1 entry2752 := by decide +kernel

theorem cost1_base_val : cost1 base = 4679424 := by decide +kernel

/-! ### (a) single-depth reductions that remove the excess -/

theorem d0_ok : cost1 (base.set 0 4046) = 4177920 := by decide +kernel
theorem d0_min : cost1 (base.set 0 4047) = 4178016 := by decide +kernel
theorem d4_ok : cost1 (base.set 4 17) = 4177152 := by decide +kernel
theorem d4_min : cost1 (base.set 4 18) = 4178688 := by decide +kernel
theorem d7_ok : cost1 (base.set 7 28) = 4175616 := by decide +kernel
theorem d7_min : cost1 (base.set 7 29) = 4187904 := by decide +kernel

theorem d0_le : cost1 (base.set 0 4046) ≤ limit := by decide +kernel
theorem d4_le : cost1 (base.set 4 17) ≤ limit := by decide +kernel
theorem d7_le : cost1 (base.set 7 28) ≤ limit := by decide +kernel
theorem d0_gt : limit < cost1 (base.set 0 4047) := by decide +kernel
theorem d4_gt : limit < cost1 (base.set 4 18) := by decide +kernel
theorem d7_gt : limit < cost1 (base.set 7 29) := by decide +kernel

/-! ### (b) depths 1, 2, 3, 5, 6 cannot remove the excess alone -/

theorem d1_floor5 : cost1 (base.set 1 5) = 4242048 := by decide +kernel
theorem d2_floor5 : cost1 (base.set 2 5) = 4226304 := by decide +kernel
theorem d3_floor5 : cost1 (base.set 3 5) = 4201728 := by decide +kernel
theorem d5_floor5 : cost1 (base.set 5 5) = 4264704 := by decide +kernel
theorem d6_floor5 : cost1 (base.set 6 5) = 4212480 := by decide +kernel

/-- Cap `4` (cost `max 9 8 = 9`) is the true floor; it saves slightly more than cap `5`. -/
theorem d1_floor4 : cost1 (base.set 1 4) = 4241952 := by decide +kernel
theorem d2_floor4 : cost1 (base.set 2 4) = 4226112 := by decide +kernel
theorem d3_floor4 : cost1 (base.set 3 4) = 4201344 := by decide +kernel
theorem d5_floor4 : cost1 (base.set 5 4) = 4263168 := by decide +kernel
theorem d6_floor4 : cost1 (base.set 6 4) = 4209408 := by decide +kernel

theorem floors_gt :
    limit < cost1 (base.set 1 4) ∧ limit < cost1 (base.set 2 4) ∧ limit < cost1 (base.set 3 4) ∧
    limit < cost1 (base.set 5 4) ∧ limit < cost1 (base.set 6 4) ∧
    limit < cost1 (base.set 1 5) ∧ limit < cost1 (base.set 2 5) ∧ limit < cost1 (base.set 3 5) ∧
    limit < cost1 (base.set 5 5) ∧ limit < cost1 (base.set 6 5) := by decide +kernel

/-! ### (c) the deepest-first reduction -/

/-- Only depth 7, `69 → 28`, leaves `2304` bytes of slack. -/
theorem deepest_slack : cost1 (base.set 7 28) = 4177920 - 2304 := by decide +kernel

/-! ### (d) the other trees are untouched -/

theorem tree0_le : levels2752 0 entry2752 ≤ limit := by decide +kernel
theorem tree2_le : levels2752 2 entry2752 ≤ limit := by decide +kernel

theorem three_trees_with_d7 :
    levels2752 0 entry2752 ≤ limit ∧ cost1 (base.set 7 28) ≤ limit ∧
      levels2752 2 entry2752 ≤ limit := by decide +kernel

#print axioms limit_eq
#print axioms cost1_base
#print axioms cost1_base_val
#print axioms d0_ok
#print axioms d0_min
#print axioms d4_ok
#print axioms d4_min
#print axioms d7_ok
#print axioms d7_min
#print axioms d0_le
#print axioms d4_le
#print axioms d7_le
#print axioms d0_gt
#print axioms d4_gt
#print axioms d7_gt
#print axioms d1_floor5
#print axioms d2_floor5
#print axioms d3_floor5
#print axioms d5_floor5
#print axioms d6_floor5
#print axioms floors_gt
#print axioms deepest_slack
#print axioms three_trees_with_d7
end Uniform2752.EntryRoom
