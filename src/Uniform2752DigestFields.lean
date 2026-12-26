import Uniform2752DigestCensus

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart): clause 1f of the candidate law (the route and the rank digits of
the selected packet), as JOINT uniformity.
Statement first:
* `pickF mark a`: the place, the route and the rank digits of the packet selected by the answer
  `a` against the mark `mark` (`none` if `a` fails `good` or its token is not the marked one).
  The route is `Route = Fin 64 × Fin 2^46` (owner and turn) and the ranks `Ranks = Fin 255^15`
  (the block words and the guard).
* `fields_count`: for every mark, place `s` and every pair `(r, k)` of a route and rank digits,
  the number of answers with `pickF mark a = some (s, r, k)` is `197 * rawMass s * 16773`.
  The number does not depend on `(r, k)`, and `rawMass s` is the mass of `s`, so given a selected
  place of positive mass the pair `(route, ranks)` is uniform on `Route × Ranks`.
* `fields_law`: the same as a probability, `197 * rawMass s * 16773 / 2^256`.
* `fields_uniform`: the probability is the same at all `(r, k)` and `(r', k')`.
No clock appears: the clocks of clause 1f have no content beyond the ranks, and a fresh-turn
requirement is not stated here. The marginal laws are not claimed (they follow from this one).
The hypotheses are jointly satisfiable: there are none beyond the layout of the digest. -/

namespace Uniform2752.Digest
open Alias29 (S0 S1 S2 S3 rawMass multiplicity)
open Alias29.U2754.Digest (X Route Ranks)
open Finset ShrincsGolfCandidate.Match
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 3500

def pickF (mark : Mark) (a : BitVec 256) : Option (Place × Route × Ranks) :=
  if h : good a then
    let u := layout ⟨a, h⟩
    if u.2 = mark u.1 then some (u.1.1, u.1.2.2.2.1, u.1.2.2.2.2.1) else none
  else none

variable (mark : Mark)

theorem fields_count (s : Place) (r : Route) (k : Ranks) :
    (∑ a, if pickF mark a = some (s, r, k) then (1 : ℕ) else 0) = 197 * rawMass s * 16773 := by
  let indicator (u : Packet × Token) : ℕ :=
    if u.2 = mark u.1 ∧ (u.1.1 = s ∧ u.1.2.2.2.1 = r ∧ u.1.2.2.2.2.1 = k) then 1 else 0
  have yes (a : Accepted) : (if pickF mark a.val = some (s, r, k) then (1 : ℕ) else 0) =
      indicator (layout a) := by
    simp only [pickF, dif_pos a.property, indicator]
    by_cases e : (layout a).2 = mark (layout a).1 <;> simp [e]
  have no (a : {a // ¬ good a}) : ¬ pickF mark a.val = some (s, r, k) := by
    simp [pickF, a.property]
  have one (u : Packet) : (∑ t, indicator (u, t)) =
      if u.1 = s ∧ u.2.2.2.1 = r ∧ u.2.2.2.2.1 = k then 1 else 0 := by
    by_cases h : u.1 = s ∧ u.2.2.2.1 = r ∧ u.2.2.2.2.1 = k <;> simp [indicator, h]
  rw [← Fintype.sum_subtype_add_sum_subtype good]
  simp only [yes, no, if_false, sum_const_zero, add_zero]
  rw [Equiv.sum_comp layout indicator, Fintype.sum_prod_type]
  simp only [one, Fintype.sum_sigma]
  have inner : ∀ (_ : Fin 197) (_ : Fin (rawMass s)),
      (∑ a : Fin 64, ∑ b : Fin (2 ^ 46), ∑ kk : Ranks, ∑ _j : Fin 16773,
        (if True ∧ (a, b) = r ∧ kk = k then (1 : ℕ) else 0)) = 16773 := by
    intro _ _
    simp only [true_and, Prod.ext_iff]
    rw [Finset.sum_eq_single r.1]
    · rw [Finset.sum_eq_single r.2]
      · rw [Finset.sum_eq_single k]
        · simp
        · intro kk _ hk
          simp [hk]
        · intro h
          exact absurd (mem_univ k) h
      · intro b _ hb
        simp [hb]
      · intro h
        exact absurd (mem_univ _) h
    · intro a _ ha
      simp [ha]
    · intro h
      exact absurd (mem_univ _) h
  rw [Finset.sum_eq_single s]
  · simp only [Fintype.sum_prod_type]
    calc _ = ∑ _x : Fin 197, ∑ _y : Fin (rawMass s), (16773 : ℕ) :=
          Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => inner x y
      _ = _ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring
  · intro b _ hb
    simp [hb]
  · intro h
    exact absurd (mem_univ s) h

theorem fields_law (s : Place) (r : Route) (k : Ranks) :
    pr (fun a => pickF mark a = some (s, r, k)) =
      (((197 * rawMass s * 16773 : ℕ) : ℚ) / 2 ^ 256 : ℚ) := by
  have eq := fields_count mark s r k
  rw [sum_boole, Nat.cast_id] at eq
  have size : Fintype.card (BitVec 256) = 2^256 := by
    let e : BitVec 256 ≃ Fin (2^256) := ⟨BitVec.toFin, BitVec.ofFin, fun _ => rfl, fun _ => rfl⟩
    rw [Fintype.card_congr e, Fintype.card_fin]
  rw [pr_card, eq, size]
  simp only [Rat.cast_div, Rat.cast_natCast, Rat.cast_pow, Rat.cast_ofNat,
    Nat.cast_pow, Nat.cast_ofNat]

theorem fields_uniform (s : Place) (r r' : Route) (k k' : Ranks) :
    pr (fun a => pickF mark a = some (s, r, k)) = pr (fun a => pickF mark a = some (s, r', k')) := by
  rw [fields_law, fields_law]

#print axioms fields_count
#print axioms fields_law
#print axioms fields_uniform
end
end Uniform2752.Digest
