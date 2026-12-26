import Uniform2752QuietModes

/-! Statement and proofs; built by the lead before landing.

Adapted from `Uniform2752QuietModes.pinned_row`; changes: the same pinned row, stated for a set `S` that only carries the depth-4
prefix clauses of one slice of `CoupledPair4` (no nonemptiness or dark-block clauses), and read off both sides of the pair.
Statement first.
`prefix_row`: for `Sparse (routeOf k) blank S 4 (2^40)` and every `x ∈ S` with `x.1 = p₄.1`, `read (routeOf k x) 0 4 = p₄.2`
and `(routeOf k x).site 44 ≠ c` (`c = (fromRoute (coreWord k z)).site 44`): `Bounds c (distribution (routeOf k) S (2^40) c) 0 (1 / 2048)`.
`pair_row_fst`, `pair_row_snd`: the same `Bounds` for `A p₄` and `B p₄` of `CoupledPair4 k z 11 A B`, for every `p₄`.
The hypotheses are jointly satisfiable (for example `S = ∅`, or a single off-root helper). -/

namespace Uniform2754.ChainDetailed.Product
open Finset Short2755.Primary.RootGame Short2755.Primary.RootGame.Alias29
open Reentry Contacts Paths PhysicalRanks
open scoped Classical BigOperators NNRat
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 8000
noncomputable section

theorem prefix_row (k : Fin 3) (z : Reentry.Core k) (p : Reentry.Prefix4 k)
    (S : Finset (Reentry.Core k))
    (hs : Reentry.Sparse (Reentry.routeOf k) (Reentry.blank : Reentry.Core k → Unit) S 4 ((2 : ℚ) ^ 40))
    (hx : ∀ x ∈ S, x.1 = p.1 ∧ Reentry.read (Reentry.routeOf k x) 0 4 = p.2 ∧
      (Reentry.routeOf k x).site (4 * 11) ≠ (fromRoute (Reentry.coreWord k z)).site (4 * 11)) :
    Bounds ((fromRoute (Reentry.coreWord k z)).site 44)
      (distribution (Reentry.routeOf k) S ((2 : ℚ) ^ 40) ((fromRoute (Reentry.coreWord k z)).site 44))
      0 (1 / 2048) := by
  have hA := Reentry.canonical k
  have h1 := card_le_keys (Reentry.routeOf k) Reentry.blank S 4 ((2 : ℚ) ^ 40) hs
  have hone : ((S.image (Reentry.blank : Reentry.Core k → Unit)).card : ℚ) ≤ 1 := by
    exact_mod_cast (card_le_one.mpr fun _ _ _ _ => rfl)
  have hc : (S.card : ℚ) ≤ 2 ^ 40 := by
    have h2 : (S.card : ℚ) ≤ 1 * (2 : ℚ) ^ 40 :=
      h1.trans (mul_le_mul_of_nonneg_right hone (by positivity))
    rwa [one_mul] at h2
  refine Reentry.pin_bounds (Reentry.routeOf k) S _ hs
    (((p.1.val * 2 ^ 4 + encode 4 p.2) % 2049)) (fun x hx' => ?_) (fun x hx' => ?_) hc
  · have h := position (Reentry.routeOf k x) 0 4
    obtain ⟨e1, e2, _⟩ := hx x hx'
    rw [zero_add] at h
    rw [h, e2, hA.1 x, e1]
  · exact (hx x hx').2.2

theorem pair_row_fst (k : Fin 3) (z : Reentry.Core k)
    (A B : Reentry.Prefix4 k → Finset (Reentry.Core k)) (hC : CoupledPair4 k z 11 A B)
    (p : Reentry.Prefix4 k) :
    Bounds ((fromRoute (Reentry.coreWord k z)).site 44)
      (distribution (Reentry.routeOf k) (A p) ((2 : ℚ) ^ 40) ((fromRoute (Reentry.coreWord k z)).site 44))
      0 (1 / 2048) :=
  prefix_row k z p (A p) (hC.2 p).2.1 fun x hx =>
    ⟨((hC.2 p).2.2.2.1 x hx).1, ((hC.2 p).2.2.2.1 x hx).2.1, ((hC.2 p).2.2.2.1 x hx).2.2.1⟩

theorem pair_row_snd (k : Fin 3) (z : Reentry.Core k)
    (A B : Reentry.Prefix4 k → Finset (Reentry.Core k)) (hC : CoupledPair4 k z 11 A B)
    (p : Reentry.Prefix4 k) :
    Bounds ((fromRoute (Reentry.coreWord k z)).site 44)
      (distribution (Reentry.routeOf k) (B p) ((2 : ℚ) ^ 40) ((fromRoute (Reentry.coreWord k z)).site 44))
      0 (1 / 2048) :=
  prefix_row k z p (B p) (hC.2 p).2.2.1 fun y hy =>
    ⟨((hC.2 p).2.2.2.2 y hy).1, ((hC.2 p).2.2.2.2 y hy).2.1, ((hC.2 p).2.2.2.2 y hy).2.2.1⟩

#print axioms prefix_row
#print axioms pair_row_fst
#print axioms pair_row_snd
end
end Uniform2754.ChainDetailed.Product
