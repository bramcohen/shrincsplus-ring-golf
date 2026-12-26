import Alias29ContactsOwnerSum

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart): the table-free part of `rootCost`.
`ownerSum` (Alias29ContactsOwnerSum 90) bounds the root sum by
`2^(44 q) * ownerNumerator u q F` with
`ownerNumerator u q F = ∑ k ≤ q, choose q k * (u-1)^(q-k) * F (zeroState k) 16`.
Here it is rewritten as a weighted average over the number `k` of owners at the
root site, with the weights `rootWeight u q k = choose q k * (u-1)^(q-k) / u^q`:
* `rootWeight_nonneg`, `rootWeight_sum` (the weights sum to `1`, binomial theorem
  for `(1 + (u-1))^q = u^q`), `rootWeight_le`
  (`rootWeight u q k ≤ choose q k / u^k`, from `u - 1 ≤ u`);
* `ownerNumerator_eq`: `ownerNumerator u q F = u^q * ∑ k, rootWeight u q k * F (zeroState k) 16`;
* `rootNumerator`: `∑ a, value p v U a 0 16 ≤ (2^44 * u)^(card H) *
  ∑ k ≤ card H, rootWeight u (card H) k * F (zeroState k) 16`.
The factor `(2^44 * u)^q` is the normaliser that `Load.unitCap k / (width k * 2^44)`
(`commonScale`, Alias29ContactsGridBase 12) is compared with in `rootCost`; no table,
no `Cst` and no state map is used.
The hypotheses are jointly satisfiable: `Width u` is one of three values of `u`
(`hu`), `auth` and `h` are the hypotheses of `ownerSum`. -/

namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Contacts Paths
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

def rootWeight (u q k : ℕ) : ℚ := (q.choose k : ℚ) * ((u-1:ℕ):ℚ)^(q-k) / (u:ℚ)^q

theorem rootWeight_nonneg (u q k : ℕ) : 0 ≤ rootWeight u q k := by
  unfold rootWeight
  positivity

theorem rootWeight_sum {u : ℕ} (hu : 1 ≤ u) (q : ℕ) :
    ∑ k ∈ range (q+1), rootWeight u q k = 1 := by
  have hne : (u:ℚ)^q ≠ 0 := pow_ne_zero _ (by exact_mod_cast (by omega : u ≠ 0))
  unfold rootWeight
  rw [← sum_div, div_eq_one_iff_eq hne]
  have e : (1:ℚ) + ((u-1:ℕ):ℚ) = u := by
    rw [Nat.cast_sub hu]
    ring
  have h := add_pow (1:ℚ) ((u-1:ℕ):ℚ) q
  rw [e] at h
  refine Eq.trans ?_ h.symm
  refine sum_congr rfl fun m _ => ?_
  rw [one_pow]
  ring

theorem rootWeight_le {u q k : ℕ} (hu : 1 ≤ u) (hk : k ≤ q) :
    rootWeight u q k ≤ (q.choose k : ℚ) / (u:ℚ)^k := by
  have hu0 : (0:ℚ) < u := by exact_mod_cast hu
  have h1 : ((u-1:ℕ):ℚ) ≤ u := by
    rw [Nat.cast_sub hu]
    linarith
  have h2 : ((u-1:ℕ):ℚ)^(q-k) ≤ (u:ℚ)^(q-k) :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) h1 _
  have e : (u:ℚ)^q = (u:ℚ)^k * (u:ℚ)^(q-k) := by
    rw [← pow_add, Nat.add_sub_cancel' hk]
  unfold rootWeight
  rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
  have hc : (0:ℚ) ≤ q.choose k := Nat.cast_nonneg _
  have := mul_le_mul_of_nonneg_left h2 (mul_nonneg hc (pow_nonneg hu0.le k))
  nlinarith [this]

theorem ownerNumerator_eq {u : ℕ} (hu : 1 ≤ u) (q : ℕ) (F : Next) :
    ownerNumerator u q F =
      (u:ℚ)^q * ∑ k ∈ range (q+1), rootWeight u q k * F (zeroState k) 16 := by
  have hne : (u:ℚ)^q ≠ 0 := pow_ne_zero _ (by exact_mod_cast (by omega : u ≠ 0))
  unfold ownerNumerator rootWeight
  rw [mul_sum]
  refine sum_congr rfl fun k _ => ?_
  field_simp

theorem rootNumerator {H X : Type} [Fintype H] [DecidableEq H] [Fintype X] [DecidableEq X]
    {u : ℕ} (p : X → Path) (key : X → Fin u) (v : Word44) (U : (H → X) → Terms)
    (hu : Width u) (auth : Authentic p key) {F : Next} (h : Good p key v U 0 F) :
    (∑ a, value p v U a 0 16) ≤ ((2:ℚ)^44 * u)^(Fintype.card H) *
      ∑ k ∈ range (Fintype.card H + 1), rootWeight u (Fintype.card H) k * F (zeroState k) 16 := by
  have hu1 : 1 ≤ u := by rcases hu with rfl | rfl | rfl <;> norm_num
  have s := ownerSum (p := p) (key := key) (v := v) (U := U) hu auth h
  rw [ownerNumerator_eq hu1] at s
  rw [mul_pow, ← pow_mul]
  calc _ ≤ _ := s
    _ = _ := by ring

#print axioms rootWeight_nonneg
#print axioms rootWeight_sum
#print axioms rootWeight_le
#print axioms ownerNumerator_eq
#print axioms rootNumerator
end
end Short2755.Primary.RootGame.Alias29.Reentry
