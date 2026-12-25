import Alias29PortNode
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Data.Nat.Choose.Multinomial

/-! Statement and proofs; built by the lead before landing.

Stage 1 of `docs/reduction/Layer0TotalCount.md`: the real-valued inequality of section 2, for an arbitrary finite alphabet `R` (no Nat arithmetic, no `check1D`).

**Statement** (`total1D_le`): for `0 < z ≤ 1`, `0 < t`,
`pT R n n (T + 1) * z ^ T * (|R| * t) ^ (2 * n) ≤ (n !) ^ 2 * cpow (psi z t n) |R| (2 * n)`,
where `wab z t a b = t^a/a! * (t^b/b!) * z^(a*b)`, `psi z t n d = ∑_{a + b = d, a, b ≤ n} wab z t a b`, `cmul F G d = ∑_{i + j = d} F i * G j`, and `cpow F k` is the `k`-fold Cauchy power
(`cpow F 0 = δ₀`, `cpow F (k + 1) = cmul F (cpow F k)`; `(F * G)(d)` depends only on the indices `≤ d`, so no truncation is needed for a fixed degree).

**Proof chain, and what is reused.**
1. Markov (step 1 of the page): `pT_zs_le`, a copy of the first half of the proof of `pT_le` (Alias29PortNode 22-43) stated as its own lemma, since `pT_le` itself only gives the Poissonised form. `pT_le` was not usable as stated.
2. The exact occupancy expansion: `multi_exp` (the multinomial theorem `Finset.sum_pow_eq_sum_piAntidiag` with `Nat.multinomial_spec`: `(∑ y_r)^n / n! = ∑_{a, ∑ a = n} ∏ y_r^{a_r}/a_r!`) replaces the iterated `ex_add_le` of the page (that lemma is an inequality for the truncated exponential; the exact identity is wanted here, so `ex_add_le` and `gen_le` were not used).
   `Zs_div` and `Zs_expand` use `Zs_eq` (Alias29PortChernoff 47-52) and the identity `prod_Y`, which is the `this` inside `gen_le` (Alias29PortChernoff 97-118) as a lemma, with `Fintype.sum_pow`.
3. The relaxation (`relax`): the sum over pairs `(a, b)` of tuples with `∑ a = ∑ b = n` is at most the sum over all `q : R → (ℕ × ℕ)` with entries `≤ n` and `∑ (q r).1 + (q r).2 = 2 n` (the first map is injective), and that sum is the coefficient of `X^(2 n)` in `(∑_{p ∈ box} C (wab p) X^(p.1 + p.2))^|R|` (`Finset.prod_univ_sum`, `Polynomial.coeff_C_mul_X_pow`), which is `cpow` by `cpow_eq` (`Polynomial.coeff_mul`).

**Joint satisfiability.** The hypotheses `0 < z ≤ 1`, `0 < t` hold at `z = t = 1`; `R` is any nonempty finite type with decidable equality (for example `Fin (2 ^ b)`); the statement is a real inequality with no further hypothesis. -/
set_option autoImplicit false
set_option maxRecDepth 4000
set_option linter.unusedSimpArgs false
open Finset BigOperators

namespace ShrincsGolfCandidate.Match

/-- The weight of one residue holding `a` balls of the first list and `b` of the second. -/
noncomputable def wab (z t : ℝ) (a b : ℕ) : ℝ := t ^ a / a.factorial * (t ^ b / b.factorial) * z ^ (a * b)

/-- The one-residue kernel: total weight at total ball count `d`. -/
noncomputable def psi (z t : ℝ) (n d : ℕ) : ℝ :=
  ∑ p ∈ (range (n + 1) ×ˢ range (n + 1)).filter (fun p => p.1 + p.2 = d), wab z t p.1 p.2

/-- The Cauchy product. -/
noncomputable def cmul (F G : ℕ → ℝ) (d : ℕ) : ℝ := ∑ p ∈ antidiagonal d, F p.1 * G p.2

/-- The `k`-fold Cauchy power. -/
noncomputable def cpow (F : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0 => fun d => if d = 0 then 1 else 0
  | k + 1 => cmul F (cpow F k)

/-- The kernel as a polynomial. -/
noncomputable def Psi (z t : ℝ) (n : ℕ) : Polynomial ℝ :=
  ∑ p ∈ range (n + 1) ×ˢ range (n + 1), Polynomial.C (wab z t p.1 p.2) * Polynomial.X ^ (p.1 + p.2)

lemma coeff_Psi (z t : ℝ) (n d : ℕ) : (Psi z t n).coeff d = psi z t n d := by
  unfold Psi psi
  rw [Polynomial.finset_sum_coeff, sum_filter]
  refine sum_congr rfl fun p _ => ?_
  rw [Polynomial.coeff_C_mul_X_pow]
  by_cases h : p.1 + p.2 = d
  · simp [h]
  · simp [h, Ne.symm h]

lemma cpow_eq (z t : ℝ) (n : ℕ) : ∀ k N, cpow (psi z t n) k N = ((Psi z t n) ^ k).coeff N := by
  intro k
  induction k with
  | zero =>
    intro N
    simp only [cpow, pow_zero, Polynomial.coeff_one]
  | succ k ih =>
    intro N
    rw [pow_succ', Polynomial.coeff_mul]
    simp only [cpow, cmul]
    refine sum_congr rfl fun p _ => ?_
    rw [coeff_Psi, ih]

lemma wab_nonneg (z t : ℝ) (hz : 0 ≤ z) (ht : 0 ≤ t) (a b : ℕ) : 0 ≤ wab z t a b := by
  unfold wab
  positivity

/-- Two tuples as one tuple of pairs. -/
def pairUp {R : Type*} (x : (R → ℕ) × (R → ℕ)) : R → ℕ × ℕ := fun r => (x.1 r, x.2 r)

lemma pairUp_inj {R : Type*} : Function.Injective (pairUp (R := R)) := by
  intro x y h
  refine Prod.ext (funext fun r => ?_) (funext fun r => ?_)
  · exact (Prod.ext_iff.1 (congrFun h r)).1
  · exact (Prod.ext_iff.1 (congrFun h r)).2

variable {R : Type*} [Fintype R] [DecidableEq R]

/-- Markov, as in the first half of the proof of `pT_le`. -/
lemma pT_zs_le [Nonempty R] (z : ℝ) (hz : 0 < z) (hz1 : z ≤ 1) (n m T : ℕ) :
    pT R n m (T + 1) * z ^ T ≤ Zs R z n m / (Fintype.card R : ℝ) ^ (n + m) := by
  have : Zs R z n m / (Fintype.card R : ℝ) ^ (n + m)
      = 𝔼 p : (Fin n → R) × (Fin m → R), wt z p.1 p.2 := by
    rw [Fintype.expect_eq_sum_div_card, Fintype.sum_prod_type, sum_comm]
    simp [Zs, pow_add]
  rw [this, pT, pr, expect_mul]
  refine ex_le_ex fun p => ?_
  rw [wt_eq]
  split_ifs with h
  · rw [one_mul]; exact pow_le_pow_of_le_one hz.le hz1 (Nat.lt_succ_iff.1 h)
  · rw [zero_mul]; positivity

/-- The multinomial theorem, normalised. -/
lemma multi_exp (s : Finset R) (y : R → ℝ) (n : ℕ) :
    (∑ r ∈ s, y r) ^ n / n.factorial
      = ∑ a ∈ piAntidiag s n, ∏ r ∈ s, y r ^ a r / (a r).factorial := by
  rw [Finset.sum_pow_eq_sum_piAntidiag, sum_div]
  refine sum_congr rfl fun a ha => ?_
  have hs : ∑ i ∈ s, a i = n := (Finset.mem_piAntidiag.1 ha).1
  have h := Nat.multinomial_spec s a
  rw [hs] at h
  have hf : (∏ i ∈ s, ((a i).factorial : ℝ)) * (Nat.multinomial s a : ℝ) = n.factorial := by
    exact_mod_cast h
  have hp : (0 : ℝ) < ∏ i ∈ s, ((a i).factorial : ℝ) := prod_pos fun _ _ => by positivity
  have hm : (Nat.multinomial s a : ℝ) ≠ 0 := by exact_mod_cast (Nat.multinomial_pos s a).ne'
  have hp' : (∏ i ∈ s, ((a i).factorial : ℝ)) ≠ 0 := hp.ne'
  rw [prod_div_distrib, ← hf]
  field_simp

/-- `∏_r (∏_j [r = g j] z)^(a r) = ∏_j z^(a (g j))`. -/
lemma prod_Y (z : ℝ) {m : ℕ} (a : R → ℕ) (g : Fin m → R) :
    ∏ r, (∏ j, if r = g j then z else 1) ^ a r = ∏ j, z ^ a (g j) := by
  simp_rw [← prod_pow]
  rw [prod_comm]
  refine prod_congr rfl fun j _ => ?_
  rw [prod_eq_single (g j)]
  · simp
  · intro r _ hr; simp [hr]
  · simp

/-- One normalisation of `Zs`. -/
lemma Zs_div (z : ℝ) (n : ℕ) :
    Zs R z n n / n.factorial = ∑ a ∈ piAntidiag (univ : Finset R) n,
      (∏ r, (1 : ℝ) / (a r).factorial) * (∑ r, z ^ a r) ^ n := by
  rw [Zs_eq, sum_div]
  have h1 : ∀ g : Fin n → R, (∑ r, ∏ j, if r = g j then z else 1) ^ n / n.factorial
      = ∑ a ∈ piAntidiag (univ : Finset R) n, ∏ r, (∏ j, if r = g j then z else 1) ^ a r / (a r).factorial :=
    fun g => multi_exp univ (fun r => ∏ j, if r = g j then z else 1) n
  rw [sum_congr rfl (fun g _ => h1 g), sum_comm]
  refine sum_congr rfl fun a _ => ?_
  have e : ∀ g : Fin n → R, ∏ r, (∏ j, if r = g j then z else 1) ^ a r / (a r).factorial
      = (∏ r, (1 : ℝ) / (a r).factorial) * ∏ j, z ^ a (g j) := by
    intro g
    rw [← prod_Y z a g, ← prod_mul_distrib]
    refine prod_congr rfl fun r _ => ?_
    ring
  rw [sum_congr rfl (fun g _ => e g), ← mul_sum, ← Fintype.sum_pow (fun r => z ^ a r) n]

/-- The exact occupancy expansion of `Zs`. -/
lemma Zs_expand (z : ℝ) (n : ℕ) :
    Zs R z n n / (n.factorial : ℝ) ^ 2
      = ∑ a ∈ piAntidiag (univ : Finset R) n, ∑ b ∈ piAntidiag (univ : Finset R) n,
          ∏ r, ((1 : ℝ) / (a r).factorial * (z ^ (a r * b r) / (b r).factorial)) := by
  have h := Zs_div (R := R) z n
  rw [pow_two, ← div_div, h, sum_div]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_div_assoc, multi_exp univ (fun r => z ^ a r) n, mul_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun r _ => ?_
  rw [← pow_mul]

/-- The scale `t ^ (2 n)` distributes over the residues. -/
lemma t_scale (z t : ℝ) (n : ℕ) (a b : R → ℕ) (ha : ∑ r, a r = n) (hb : ∑ r, b r = n) :
    t ^ (2 * n) * ∏ r, ((1 : ℝ) / (a r).factorial * (z ^ (a r * b r) / (b r).factorial))
      = ∏ r, wab z t (a r) (b r) := by
  have e : t ^ (2 * n) = (∏ r, t ^ a r) * ∏ r, t ^ b r := by
    rw [prod_pow_eq_pow_sum, prod_pow_eq_pow_sum, ha, hb, ← pow_add]
    congr 1
    omega
  rw [e, ← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun r _ => ?_
  unfold wab
  ring

/-- The relaxation to the total ball count. -/
lemma relax (w : ℕ → ℕ → ℝ) (hw : ∀ a b, 0 ≤ w a b) (n : ℕ) :
    ∑ a ∈ piAntidiag (univ : Finset R) n, ∑ b ∈ piAntidiag (univ : Finset R) n, ∏ r, w (a r) (b r)
      ≤ ((∑ p ∈ range (n + 1) ×ˢ range (n + 1), Polynomial.C (w p.1 p.2) * Polynomial.X ^ (p.1 + p.2)) ^
          Fintype.card R).coeff (2 * n) := by
  have hpow : (∑ p ∈ range (n + 1) ×ˢ range (n + 1), Polynomial.C (w p.1 p.2) * Polynomial.X ^ (p.1 + p.2)) ^
      Fintype.card R = ∏ _r : R, ∑ p ∈ range (n + 1) ×ˢ range (n + 1), Polynomial.C (w p.1 p.2) * Polynomial.X ^ (p.1 + p.2) := by
    rw [prod_const, card_univ]
  have key : ∀ q : R → ℕ × ℕ, (∏ r, (Polynomial.C (w (q r).1 (q r).2) * Polynomial.X ^ ((q r).1 + (q r).2) : Polynomial ℝ))
      = Polynomial.C (∏ r, w (q r).1 (q r).2) * Polynomial.X ^ (∑ r, ((q r).1 + (q r).2)) := by
    intro q
    rw [prod_mul_distrib, ← map_prod, prod_pow_eq_pow_sum]
  have hR : ((∑ p ∈ range (n + 1) ×ˢ range (n + 1), Polynomial.C (w p.1 p.2) * Polynomial.X ^ (p.1 + p.2)) ^
        Fintype.card R).coeff (2 * n)
      = ∑ q ∈ (Fintype.piFinset fun _ : R => range (n + 1) ×ˢ range (n + 1)).filter
          (fun q => 2 * n = ∑ r, ((q r).1 + (q r).2)), ∏ r, w (q r).1 (q r).2 := by
    rw [hpow, prod_univ_sum (fun _ : R => range (n + 1) ×ˢ range (n + 1))
      (fun _ p => Polynomial.C (w p.1 p.2) * Polynomial.X ^ (p.1 + p.2)), Polynomial.finset_sum_coeff, sum_filter]
    refine sum_congr rfl fun q _ => ?_
    have hk := congrArg (fun P : Polynomial ℝ => P.coeff (2 * n)) (key q)
    simp only [Polynomial.coeff_C_mul_X_pow] at hk
    exact hk
  rw [hR, ← sum_product']
  calc ∑ x ∈ piAntidiag (univ : Finset R) n ×ˢ piAntidiag (univ : Finset R) n, ∏ r, w (x.1 r) (x.2 r)
      = ∑ q ∈ (piAntidiag (univ : Finset R) n ×ˢ piAntidiag (univ : Finset R) n).image pairUp,
          ∏ r, w (q r).1 (q r).2 :=
        (sum_image (f := fun q : R → ℕ × ℕ => ∏ r, w (q r).1 (q r).2) (fun x _ y _ h => pairUp_inj h)).symm
    _ ≤ _ := by
        refine sum_le_sum_of_subset_of_nonneg ?_ fun q _ _ => prod_nonneg fun r _ => hw _ _
        intro q hq
        obtain ⟨x, hx, rfl⟩ := mem_image.1 hq
        obtain ⟨hxa, hxb⟩ := mem_product.1 hx
        have ha : ∑ i, x.1 i = n := (mem_piAntidiag.1 hxa).1
        have hb : ∑ i, x.2 i = n := (mem_piAntidiag.1 hxb).1
        rw [mem_filter, Fintype.mem_piFinset]
        refine ⟨fun r => ?_, ?_⟩
        · have h1 : x.1 r ≤ ∑ i, x.1 i := single_le_sum (f := x.1) (fun _ _ => Nat.zero_le _) (mem_univ r)
          have h2 : x.2 r ≤ ∑ i, x.2 i := single_le_sum (f := x.2) (fun _ _ => Nat.zero_le _) (mem_univ r)
          simp only [pairUp, mem_product, mem_range]
          omega
        · simp only [pairUp]
          rw [sum_add_distrib, ha, hb]
          omega

/-- The scaled expansion is at most the Cauchy power. -/
theorem scaled_le (z t : ℝ) (hz : 0 < z) (ht : 0 < t) (n : ℕ) :
    t ^ (2 * n) / (n.factorial : ℝ) ^ 2 * Zs R z n n ≤ cpow (psi z t n) (Fintype.card R) (2 * n) := by
  have e1 : t ^ (2 * n) / (n.factorial : ℝ) ^ 2 * Zs R z n n = t ^ (2 * n) * (Zs R z n n / (n.factorial : ℝ) ^ 2) := by
    rw [div_mul_eq_mul_div, mul_div_assoc]
  have e2 : t ^ (2 * n) * (Zs R z n n / (n.factorial : ℝ) ^ 2)
      = ∑ a ∈ piAntidiag (univ : Finset R) n, ∑ b ∈ piAntidiag (univ : Finset R) n, ∏ r, wab z t (a r) (b r) := by
    rw [Zs_expand, mul_sum]
    refine sum_congr rfl fun a ha => ?_
    rw [mul_sum]
    refine sum_congr rfl fun b hb => ?_
    exact t_scale z t n a b (mem_piAntidiag.1 ha).1 (mem_piAntidiag.1 hb).1
  rw [e1, e2, cpow_eq]
  exact relax (wab z t) (wab_nonneg z t hz.le ht.le) n

/-- **Stage 1**: the real-valued total-ball inequality. -/
theorem total1D_le [Nonempty R] (z t : ℝ) (hz : 0 < z) (hz1 : z ≤ 1) (ht : 0 < t) (n T : ℕ) :
    pT R n n (T + 1) * z ^ T * ((Fintype.card R : ℝ) * t) ^ (2 * n)
      ≤ (n.factorial : ℝ) ^ 2 * cpow (psi z t n) (Fintype.card R) (2 * n) := by
  have hc : (0 : ℝ) < Fintype.card R := by exact_mod_cast Fintype.card_pos
  have h1 := pT_zs_le (R := R) z hz hz1 n n T
  have h2 := scaled_le (R := R) z t hz ht n
  have hn : (0 : ℝ) < (n.factorial : ℝ) ^ 2 := by positivity
  rw [div_mul_eq_mul_div, div_le_iff₀ hn] at h2
  have e : Zs R z n n / (Fintype.card R : ℝ) ^ (n + n) * ((Fintype.card R : ℝ) * t) ^ (2 * n)
      = Zs R z n n * t ^ (2 * n) := by
    have hcn : (Fintype.card R : ℝ) ^ (2 * n) = (Fintype.card R : ℝ) ^ (n + n) := by rw [two_mul]
    have hc' : (Fintype.card R : ℝ) ≠ 0 := hc.ne'
    rw [mul_pow, hcn]
    field_simp
  calc pT R n n (T + 1) * z ^ T * ((Fintype.card R : ℝ) * t) ^ (2 * n)
      ≤ Zs R z n n / (Fintype.card R : ℝ) ^ (n + n) * ((Fintype.card R : ℝ) * t) ^ (2 * n) := by gcongr
    _ = Zs R z n n * t ^ (2 * n) := e
    _ ≤ _ := by linarith

#print axioms coeff_Psi
#print axioms cpow_eq
#print axioms pT_zs_le
#print axioms multi_exp
#print axioms Zs_expand
#print axioms relax
#print axioms scaled_le
#print axioms total1D_le

end ShrincsGolfCandidate.Match
