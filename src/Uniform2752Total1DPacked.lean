import Uniform2752Total1DCheck

/-! Statement and proofs; built by the lead before landing.

Packed form of the node checker of `Uniform2752Total1DCheck` (landed files untouched). The list form of `check1D` needs memory quadratic in `n` (about `13 KB` per multiply-add retained by the kernel); here the squarings are single `Nat` multiplications.

**Statement** (`check1DK_sound`): `check1DK b n T tn zn e W = true → pT (Fin (2 ^ b)) n n (T + 1) ≤ 1023 / 2 ^ (e + 10)`.

**The checker.** `K = 2 ^ W` (the Kronecker base), `L = psi1DU n tn zn` (the rounded-up list of `Uniform2752Total1DCheck`, whose domination `psi1DU_dom` is reused for the base case), `packL K L = ∑ L_i K ^ i`, one squaring `sqK = v * v % K ^ (N + 1)` with `N = 2 n`, `b` squarings (`powK`), and the digit `P = (v / K ^ N) % K`. There is NO rounding inside the squarings: they are exact, at scale `S ^ (2 ^ b)`, and the final comparison uses `S ^ (2 ^ b)` in place of `S`. The Bool also checks `L.sum ^ 2 ^ b < K` (no digit overflow).

**Proof.** (i) `powK_modEq`: after `b` squarings the value is congruent mod `K ^ (N + 1)` to `(packL K L) ^ (2 ^ b)` (`Nat.ModEq.mul`); it is `< K ^ (N + 1)`, hence equal to `(packL K L) ^ (2 ^ b) % K ^ (N + 1)`. (ii) `packL K L = (polyL L).eval K` for the natural-number polynomial `polyL L` (coefficients `L.getD i 0`, `coeff_polyL`), so the power is `((polyL L) ^ (2 ^ b)).eval K`. (iii) every coefficient `c_i` of that polynomial is at most `eval 1 = L.sum ^ (2 ^ b) < K` (`coeff_le_eval_one`), so the sum `∑_{i ≤ N} c_i K ^ i` is below `K ^ (N + 1)`, the terms of degree above `N` are divisible by `K ^ (N + 1)`, and the digit extraction gives `P = c_N` (`pk_mod`, `digit_extract`, `packed_digit`). (iv) `dom_real`: coefficientwise, `S * Psi ≤ map (polyL L)` (from `psi1DU_dom` and `coeff_Psi`), hence the same for the `2 ^ b`-th powers (`pow_coeff_mono`) and `cpow (psi z t n) (2 ^ b) (2 n) * S ^ (2 ^ b) ≤ c_N` (`cpow_eq`). (v) `sound_core` is the arithmetic of `check1D_sound` with `S` replaced by a positive `Sk`.
No relation between `check1DK` and `check1D` is needed.

**Joint satisfiability.** Hypotheses of `check1DK_sound` are a closed Nat computation; for `(b, n, T, tn, zn, e, W) = (0, 1, 0, 1, 1, 0, 400)`: `L = [S + 2, 2 ^ 149 + 6, 2 ^ 124 + 1]`, `L.sum < 2 ^ 161 < 2 ^ 400`, `K = 2 ^ 400`, the digit of `packL K L % K ^ 3` at `N = 2` is `2 ^ 124 + 1`, and the comparison is the one of `Uniform2752Total1DCheck` (`2 ^ 158 + ... ≤ 1023 * S`). -/
set_option autoImplicit false
set_option maxRecDepth 4000
set_option linter.unusedSimpArgs false
open Finset BigOperators

namespace ShrincsGolfCandidate.Match.Num

def packL (K : ℕ) : List ℕ → ℕ
  | [] => 0
  | c :: cs => c + K * packL K cs

def sqK (K N v : ℕ) : ℕ := v * v % K ^ (N + 1)

def powK (K N : ℕ) : ℕ → ℕ → ℕ
  | 0, v => v
  | b + 1, v => powK K N b (sqK K N v)

def check1DK (b n T tn zn e W : ℕ) : Bool :=
  let K := 2 ^ W
  let L := psi1DU n tn zn
  let v := powK K (2 * n) b (packL K L % K ^ (2 * n + 1))
  let P := v / K ^ (2 * n) % K
  let fn := Nat.factorial n
  Nat.blt (L.sum ^ 2 ^ b) K &&
    Nat.ble (P * (fn * fn) * D ^ (2 * n + T) * 2 ^ (e + 10))
      (1023 * S ^ 2 ^ b * (2 ^ b * tn) ^ (2 * n) * zn ^ T) &&
    Nat.ble 1 tn && Nat.ble 1 zn && Nat.ble zn D

/-! ### The squarings -/

lemma powK_modEq (K N : ℕ) : ∀ (b v E : ℕ), v ≡ E [MOD K ^ (N + 1)] → powK K N b v ≡ E ^ 2 ^ b [MOD K ^ (N + 1)] := by
  intro b
  induction b with
  | zero => intro v E h; simpa [powK] using h
  | succ b ih =>
    intro v E h
    have h1 : sqK K N v ≡ E * E [MOD K ^ (N + 1)] := by
      unfold sqK
      exact (Nat.mod_modEq _ _).trans (h.mul h)
    have := ih _ _ h1
    have e : (E * E) ^ 2 ^ b = E ^ 2 ^ (b + 1) := by
      rw [← pow_two, ← pow_mul, pow_succ, mul_comm]
    rw [e] at this
    simpa [powK] using this

lemma powK_lt (K N : ℕ) (hK : 0 < K) : ∀ (b v : ℕ), v < K ^ (N + 1) → powK K N b v < K ^ (N + 1) := by
  intro b
  induction b with
  | zero => intro v h; simpa [powK] using h
  | succ b ih =>
    intro v _
    simp only [powK]
    exact ih _ (Nat.mod_lt _ (pow_pos hK _))

/-! ### Polynomials with the list as coefficients -/

noncomputable def polyL : List ℕ → Polynomial ℕ
  | [] => 0
  | c :: cs => Polynomial.C c + Polynomial.X * polyL cs

lemma eval_polyL (K : ℕ) : ∀ L : List ℕ, (polyL L).eval K = packL K L := by
  intro L
  induction L with
  | nil => simp [polyL, packL]
  | cons c cs ih => simp [polyL, packL, ih]

lemma eval_one_polyL : ∀ L : List ℕ, (polyL L).eval 1 = L.sum := by
  intro L
  induction L with
  | nil => simp [polyL]
  | cons c cs ih => simp [polyL, ih]

lemma coeff_polyL : ∀ (L : List ℕ) (i : ℕ), (polyL L).coeff i = L.getD i 0 := by
  intro L
  induction L with
  | nil => intro i; simp [polyL]
  | cons c cs ih =>
    intro i
    cases i with
    | zero => simp [polyL]
    | succ i => simp [polyL, Polynomial.coeff_X_mul, ih]

lemma coeff_le_eval_one (p : Polynomial ℕ) (i : ℕ) : p.coeff i ≤ p.eval 1 := by
  by_cases hi : i ≤ p.natDegree
  · rw [Polynomial.eval_eq_sum_range]
    simpa using Finset.single_le_sum (f := p.coeff) (fun _ _ => Nat.zero_le _)
      (mem_range.2 (Nat.lt_succ_of_le hi) : i ∈ range (p.natDegree + 1))
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    exact Nat.zero_le _

/-! ### Digits -/

lemma sum_digits_lt (c : ℕ → ℕ) (K : ℕ) : ∀ m, (∀ i < m, c i < K) → ∑ i ∈ range m, c i * K ^ i < K ^ m := by
  intro m
  induction m with
  | zero => intro _; simp
  | succ m ih =>
    intro h
    rw [sum_range_succ]
    have h1 := ih (fun i hi => h i (by omega))
    have h2 : (c m + 1) * K ^ m ≤ K * K ^ m := Nat.mul_le_mul_right _ (h m (by omega))
    rw [pow_succ]
    nlinarith

lemma pk_mod (p : Polynomial ℕ) (K N : ℕ) (hK : 0 < K) (hc : ∀ i ≤ N, p.coeff i < K) :
    (p.eval K) % K ^ (N + 1) = ∑ i ∈ range (N + 1), p.coeff i * K ^ i := by
  have hn : p.natDegree < p.natDegree + N + 2 := by omega
  rw [Polynomial.eval_eq_sum_range' hn]
  rw [← Finset.sum_range_add_sum_Ico _ (show N + 1 ≤ p.natDegree + N + 2 by omega)]
  have hdvd : K ^ (N + 1) ∣ ∑ i ∈ Ico (N + 1) (p.natDegree + N + 2), p.coeff i * K ^ i :=
    Finset.dvd_sum fun i hi => Dvd.dvd.mul_left (pow_dvd_pow K (mem_Ico.1 hi).1) _
  obtain ⟨q, hq⟩ := hdvd
  rw [hq, Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt (sum_digits_lt p.coeff K (N + 1) fun i hi => hc i (by omega))

lemma digit_extract (c : ℕ → ℕ) (K N : ℕ) (hK : 0 < K) (hc : ∀ i ≤ N, c i < K) :
    (∑ i ∈ range (N + 1), c i * K ^ i) / K ^ N % K = c N := by
  rw [sum_range_succ]
  have hlow := sum_digits_lt c K N fun i hi => hc i (by omega)
  have hpos : 0 < K ^ N := pow_pos hK _
  rw [Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hlow, zero_add]
  exact Nat.mod_eq_of_lt (hc N le_rfl)

theorem packed_digit (L : List ℕ) (K N b : ℕ) (hK : 0 < K) (hov : L.sum ^ 2 ^ b < K) :
    (powK K N b (packL K L % K ^ (N + 1))) / K ^ N % K = ((polyL L) ^ 2 ^ b).coeff N := by
  have hmod : powK K N b (packL K L % K ^ (N + 1)) ≡ (packL K L) ^ 2 ^ b [MOD K ^ (N + 1)] :=
    powK_modEq K N b _ _ (Nat.mod_modEq _ _)
  have hlt : powK K N b (packL K L % K ^ (N + 1)) < K ^ (N + 1) :=
    powK_lt K N hK b _ (Nat.mod_lt _ (pow_pos hK _))
  have hv : powK K N b (packL K L % K ^ (N + 1)) = (packL K L) ^ 2 ^ b % K ^ (N + 1) := by
    have := hmod
    unfold Nat.ModEq at this
    rw [Nat.mod_eq_of_lt hlt] at this
    exact this
  have hE : (packL K L) ^ 2 ^ b = ((polyL L) ^ 2 ^ b).eval K := by
    rw [Polynomial.eval_pow, eval_polyL]
  have hc : ∀ i ≤ N, ((polyL L) ^ 2 ^ b).coeff i < K := by
    intro i _
    refine lt_of_le_of_lt (coeff_le_eval_one _ i) ?_
    rw [Polynomial.eval_pow, eval_one_polyL]
    exact hov
  rw [hv, hE, pk_mod _ K N hK hc]
  exact digit_extract _ K N hK hc

/-! ### Domination against `cpow` -/

lemma pow_coeff_mono (A B : Polynomial ℝ) (hA : ∀ i, 0 ≤ A.coeff i) (hAB : ∀ i, A.coeff i ≤ B.coeff i) :
    ∀ k i, 0 ≤ (A ^ k).coeff i ∧ (A ^ k).coeff i ≤ (B ^ k).coeff i := by
  intro k
  induction k with
  | zero => intro i; simp [Polynomial.coeff_one]; split_ifs <;> norm_num
  | succ k ih =>
    intro i
    rw [pow_succ, pow_succ, Polynomial.coeff_mul, Polynomial.coeff_mul]
    refine ⟨sum_nonneg fun p _ => mul_nonneg (ih _).1 (hA _), sum_le_sum fun p _ => ?_⟩
    exact mul_le_mul (ih _).2 (hAB _) (hA _) ((ih _).1.trans (ih _).2)

lemma dom_real (n tn zn b : ℕ) (z t : ℝ) (hz : z = (zn : ℝ) / D) (ht : t = (tn : ℝ) / D) (hz0 : 0 ≤ z)
    (ht0 : 0 ≤ t) :
    cpow (psi z t n) (2 ^ b) (2 * n) * ((S ^ 2 ^ b : ℕ) : ℝ)
      ≤ (((polyL (psi1DU n tn zn)) ^ 2 ^ b).coeff (2 * n) : ℕ) := by
  set Q : Polynomial ℝ := (polyL (psi1DU n tn zn)).map (Nat.castRingHom ℝ) with hQ
  have hQc : ∀ i, Q.coeff i = (((psi1DU n tn zn).getD i 0 : ℕ) : ℝ) := by
    intro i
    rw [hQ, Polynomial.coeff_map, coeff_polyL]
    simp
  have hA : ∀ i, 0 ≤ (Polynomial.C (S : ℝ) * Psi z t n).coeff i := fun i => by
    rw [Polynomial.coeff_C_mul, coeff_Psi]
    exact mul_nonneg S_pos.le (psi_nonneg z t hz0 ht0 n i)
  have hAB : ∀ i, (Polynomial.C (S : ℝ) * Psi z t n).coeff i ≤ Q.coeff i := fun i => by
    rw [Polynomial.coeff_C_mul, coeff_Psi, hQc]
    have := psi1DU_dom tn zn n z t hz ht hz0 ht0 i
    linarith [mul_comm (S : ℝ) (psi z t n i)]
  have hm := (pow_coeff_mono _ _ hA hAB (2 ^ b) (2 * n)).2
  rw [mul_pow, ← Polynomial.C_pow, Polynomial.coeff_C_mul, ← cpow_eq, hQ, ← Polynomial.map_pow,
    Polynomial.coeff_map] at hm
  push_cast
  simpa [mul_comm] using hm

/-! ### The arithmetic -/

theorem sound_core (b n T tn zn e Pn Sk : ℕ) (hSk : 0 < Sk)
    (hdom : ∀ z t : ℝ, 0 ≤ z → 0 ≤ t → z = (zn : ℝ) / D → t = (tn : ℝ) / D →
      cpow (psi z t n) (2 ^ b) (2 * n) * (Sk : ℝ) ≤ (Pn : ℝ))
    (hmain : Pn * (n.factorial * n.factorial) * D ^ (2 * n + T) * 2 ^ (e + 10)
      ≤ 1023 * Sk * (2 ^ b * tn) ^ (2 * n) * zn ^ T)
    (htn : 1 ≤ tn) (hzn : 1 ≤ zn) (hznD : zn ≤ D) :
    pT (Fin (2 ^ b)) n n (T + 1) ≤ 1023 / 2 ^ (e + 10) := by
  haveI : Nonempty (Fin (2 ^ b)) := ⟨⟨0, by positivity⟩⟩
  have hD : (0 : ℝ) < D := D_pos
  have hS : (0 : ℝ) < Sk := by exact_mod_cast hSk
  have hDne : (D : ℝ) ≠ 0 := hD.ne'
  have htn' : (1 : ℝ) ≤ tn := by exact_mod_cast htn
  have hzn' : (1 : ℝ) ≤ zn := by exact_mod_cast hzn
  have hznD' : (zn : ℝ) ≤ D := by exact_mod_cast hznD
  obtain ⟨z, hz⟩ : ∃ z : ℝ, z = (zn : ℝ) / D := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = (tn : ℝ) / D := ⟨_, rfl⟩
  have hz0 : 0 < z := by rw [hz]; exact div_pos (by linarith) hD
  have hz1 : z ≤ 1 := by rw [hz, div_le_one hD]; exact hznD'
  have ht0 : 0 < t := by rw [ht]; exact div_pos (by linarith) hD
  have hP' := hdom z t hz0.le ht0.le hz ht
  have key := total1D_le (R := Fin (2 ^ b)) z t hz0 hz1 ht0 n T
  rw [Fintype.card_fin] at key
  push_cast at key
  have hmain' : ((Pn : ℝ)) * (((n.factorial : ℝ)) * (n.factorial : ℝ)) * (D : ℝ) ^ (2 * n + T) * 2 ^ (e + 10)
      ≤ 1023 * (Sk : ℝ) * ((2 : ℝ) ^ b * tn) ^ (2 * n) * (zn : ℝ) ^ T := by
    exact_mod_cast hmain
  set P : ℝ := (Pn : ℝ) with hPdef
  set Q : ℝ := cpow (psi z t n) (2 ^ b) (2 * n) with hQdef
  have hW0 : 0 < z ^ T * ((2 : ℝ) ^ b * t) ^ (2 * n) := by positivity
  have hW : z ^ T * ((2 : ℝ) ^ b * t) ^ (2 * n) = (zn : ℝ) ^ T * ((2 : ℝ) ^ b * tn) ^ (2 * n) / (D : ℝ) ^ (2 * n + T) := by
    have h1 : z ^ T = (zn : ℝ) ^ T / (D : ℝ) ^ T := by rw [hz, div_pow]
    have h2 : ((2 : ℝ) ^ b * t) ^ (2 * n) = ((2 : ℝ) ^ b * tn) ^ (2 * n) / (D : ℝ) ^ (2 * n) := by
      rw [ht, ← mul_div_assoc, div_pow]
    rw [h1, h2, pow_add]
    field_simp
    try ring
  have hQ : (n.factorial : ℝ) ^ 2 * Q ≤ (n.factorial : ℝ) ^ 2 * P / Sk := by
    rw [mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [le_div_iff₀ hS]
    exact hP'
  have hfin : (n.factorial : ℝ) ^ 2 * P / Sk ≤ 1023 / 2 ^ (e + 10) * (z ^ T * ((2 : ℝ) ^ b * t) ^ (2 * n)) := by
    rw [hW, div_le_iff₀ hS]
    have e3 : 1023 / (2 : ℝ) ^ (e + 10) * ((zn : ℝ) ^ T * ((2 : ℝ) ^ b * tn) ^ (2 * n) / (D : ℝ) ^ (2 * n + T)) * Sk
        = 1023 * Sk * ((2 : ℝ) ^ b * tn) ^ (2 * n) * (zn : ℝ) ^ T / ((2 : ℝ) ^ (e + 10) * (D : ℝ) ^ (2 * n + T)) := by
      field_simp
      try ring
    rw [e3, le_div_iff₀ (by positivity)]
    calc (n.factorial : ℝ) ^ 2 * P * ((2 : ℝ) ^ (e + 10) * (D : ℝ) ^ (2 * n + T))
        = P * ((n.factorial : ℝ) * (n.factorial : ℝ)) * (D : ℝ) ^ (2 * n + T) * 2 ^ (e + 10) := by ring
      _ ≤ _ := hmain'
  have hmul : pT (Fin (2 ^ b)) n n (T + 1) * (z ^ T * ((2 : ℝ) ^ b * t) ^ (2 * n))
      ≤ 1023 / 2 ^ (e + 10) * (z ^ T * ((2 : ℝ) ^ b * t) ^ (2 * n)) := by
    calc pT (Fin (2 ^ b)) n n (T + 1) * (z ^ T * ((2 : ℝ) ^ b * t) ^ (2 * n))
        = pT (Fin (2 ^ b)) n n (T + 1) * z ^ T * ((2 : ℝ) ^ b * t) ^ (2 * n) := by ring
      _ ≤ (n.factorial : ℝ) ^ 2 * Q := key
      _ ≤ _ := hQ
      _ ≤ _ := hfin
  exact le_of_mul_le_mul_right hmul hW0

/-! ### The soundness theorem -/

theorem check1DK_sound (b n T tn zn e W : ℕ) (h : check1DK b n T tn zn e W = true) :
    pT (Fin (2 ^ b)) n n (T + 1) ≤ 1023 / 2 ^ (e + 10) := by
  simp only [check1DK, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨hov, hmain⟩, htn⟩, hzn⟩, hznD⟩ := h
  have hK : 0 < 2 ^ W := by positivity
  rw [packed_digit (psi1DU n tn zn) (2 ^ W) (2 * n) b hK hov] at hmain
  refine sound_core b n T tn zn e _ (S ^ 2 ^ b) (pow_pos S_nat_pos _) ?_ hmain htn hzn hznD
  intro z t hz0 ht0 hz ht
  exact dom_real n tn zn b z t hz ht hz0 ht0

#print axioms packed_digit
#print axioms dom_real
#print axioms sound_core
#print axioms check1DK_sound

end ShrincsGolfCandidate.Match.Num
