import Uniform2754ChainRepairPhysicalPoolView
import Uniform2754ChainRepairPhysicalBody

/-!
Statement and proofs; built by the lead before landing.

New module (no old counterpart). Three-grid brief **WordSupply**, admission part
(`docs/reduction/ThreeGridLeanPlan.md`: "On the first aligned transition with ℓ named B labels
prove m−e ≥ ℓ"). It is the Lean form of the filter `z[2]-z[3] >= l` in `unit_tables` of
`docs/reduction/scripts/three_grid_aligned.py`, and of the lane argument in
`docs/reduction/ThreeGridSecond.md`, "A second-word exclusion", last paragraph:
"B at b<32 comes from a late visit or an idle label with next lane A. The latter contradicts
honesty at b+4 for all three roles."

Lanes are backward. In a block `[s,s+4]` with operations `u` and lanes `p` at `s+4`, the lane at
`s` is `shift u p last` (`Operation.advances`).
* `toB`: when `last = false` (so `s < 32`), the lane at `s` is `B` exactly for a late mark, or
  for an idle label whose lane at `s+4` is `A`.
* `lateOfB`: if the lane at `s+4` is honest and the path is not `near` at `s+4`, the second case
  is impossible. A label with lane `B` at `s` therefore has a late mark.
* `lateCount`: in `summarize`, `marks - early` is the number of late marks.
* `namedLe`: if `N` labels have lane `B` at `s` and none is `near` at `s+4`, then
  `N.card ≤ marks - early`. `namedStat` restates this for `Body.stat` (the strip block whose
  shape is `(k,fresh,m,e,r)`), and `filterSound` gives the `unit_tables` filter: such a block has
  `ℓ ≤ m - e` for every `ℓ ≤ N.card`.

The named roles' not being `near` at `b+4` is the paper's claim in ThreeGridSecond ("Thus near at
b+4 is false"). It is not proved here, so `far` is a hypothesis. The hypotheses are jointly
satisfiable: `N = ∅` meets them, and so does any set of late-marked labels on paths that are not
`near` at `s+4`. This module does not identify the named roles with lanes.
-/

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section

namespace Coins.Account.NamedB

/-- Before 32, lane `B` at `s` comes from a late mark or an idle label in lane `A` at `s+4`. -/
theorem toB (u : Operation) (p : Lane) :
    u.advances false p = .b ↔ u = .late ∨ (u = .idle ∧ p = .a) := by
  cases u <;> cases p <;> decide

/-- With an honest lane at `s+4` and no `near` there, lane `B` at `s` needs a late mark. -/
theorem lateOfB {u : Operation} {p : Lane} {a w : Contacts.Path} {s : ℕ}
    (h : p.honest a w (s+4)) (far : ¬ near a w (s+4)) (hb : u.advances false p = .b) :
    u = .late := by
  rcases (toB u p).mp hb with e | ⟨_,e⟩
  · exact e
  · exact absurd (h.2 e) far

variable {I : Type} [Fintype I]

theorem tagsBit (u : Operation) :
    takeBit (u.tags = true) = takeBit (u = .early) + takeBit (u = .late) := by
  cases u <;> decide

/-- `marks - early` counts the late marks. -/
theorem lateCount (u : I → Operation) (p : I → Lane) (x y : ℚ) :
    (summarize u p x y).marks - (summarize u p x y).early =
      (univ.filter fun i => u i = .late).card := by
  simp only [summarize]
  rw [sum_congr rfl (fun i _ => tagsBit (u i)),sum_add_distrib,Nat.add_sub_cancel_left,
    card_eq_sum_ones,sum_filter]
  rfl

/-- Named labels in lane `B` at `s`, none `near` at `s+4`, are at most the late marks. -/
theorem namedLe (u : I → Operation) (p : I → Lane) (path : I → Contacts.Path) (w : Contacts.Path)
    {s : ℕ} (x y : ℚ) (N : Finset I)
    (honest : ∀ i ∈ N, (p i).honest (path i) w (s+4))
    (far : ∀ i ∈ N, ¬ near (path i) w (s+4))
    (inB : ∀ i ∈ N, shift u p false i = .b) :
    N.card ≤ (summarize u p x y).marks - (summarize u p x y).early := by
  rw [lateCount]
  apply card_le_card
  intro i hi
  exact mem_filter.mpr ⟨mem_univ _,lateOfB (honest i hi) (far i hi) (inB i hi)⟩

/-- The same count for the strip block `Body.stat`. -/
theorem namedStat {n g d : ℕ} (Y : Colors.Body n) (M : Finset (Fin n)) (p : Fin n → Lane)
    (path : Fin n → Contacts.Path) (w : Contacts.Path) (N : Finset (Fin n))
    (honest : ∀ i ∈ N, (p i).honest (path i) w (d+4))
    (far : ∀ i ∈ N, ¬ near (path i) w (d+4))
    (inB : ∀ i ∈ N, shift (Y.ops g d) p false i = .b) :
    N.card ≤ (Y.stat g d M).marks - (Y.stat g d M).early := by
  have e : (Y.stat g d M).marks - (Y.stat g d M).early =
      (univ.filter fun i => Y.ops g d i = .late).card :=
    lateCount (Y.ops g d) (fun _ => .none) (Y.ranks d) (Y.marks g d M)
  rw [e]
  apply card_le_card
  intro i hi
  exact mem_filter.mpr ⟨mem_univ _,lateOfB (honest i hi) (far i hi) (inB i hi)⟩

/-- The `unit_tables` filter is sound: every `ℓ ≤ N.card` satisfies `ℓ ≤ m - e`. -/
theorem filterSound {n g d : ℕ} (Y : Colors.Body n) (M : Finset (Fin n)) (p : Fin n → Lane)
    (path : Fin n → Contacts.Path) (w : Contacts.Path) (N : Finset (Fin n)) {l : ℕ}
    (hl : l ≤ N.card)
    (honest : ∀ i ∈ N, (p i).honest (path i) w (d+4))
    (far : ∀ i ∈ N, ¬ near (path i) w (d+4))
    (inB : ∀ i ∈ N, shift (Y.ops g d) p false i = .b) :
    l ≤ (Y.stat g d M).marks - (Y.stat g d M).early :=
  hl.trans (namedStat Y M p path w N honest far inB)

end Coins.Account.NamedB
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
#print axioms Coins.Account.NamedB.toB
#print axioms Coins.Account.NamedB.lateOfB
#print axioms Coins.Account.NamedB.tagsBit
#print axioms Coins.Account.NamedB.lateCount
#print axioms Coins.Account.NamedB.namedLe
#print axioms Coins.Account.NamedB.namedStat
#print axioms Coins.Account.NamedB.filterSound
