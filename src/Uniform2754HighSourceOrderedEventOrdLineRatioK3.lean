import Uniform2754HighSourceOrderedEventOrdLineBlocksK3
/-!
Stage 3c of the K3 certificate: the ratio (R) on the list of maximal heavy stretches of a stage-1 line
(danieljperry-c1).  Additive, new names.  No `sorry`.  No blanket Mathlib import.  Imports OrdLineBlocksK3 (hence
OrdLineCertK3 and Amine's OrdKBlockProd, whose `blockProdK3_le10/16` are the per-stretch bounds).

`cnt1`, `cntBig` count the stretches of length `1` and the longer ones.  `ratio_core` is the exponent bookkeeping:
with `R >= 1` runs, `rho <= 2` isolated root kids, `s >= rho` isolated heavy sites and `b` long stretches, each isolated
site beyond the root kids costs `r1 = (f_BK f_K0) / kappa`, each long stretch `r2 = f_BK C / kappa^2`, each run
gains `6 / kappa` (`kappa <= 6`), and the two numeric checks `K kappa A^2 r2 <= 1`, `K kappa A^2 r1^2 <= 1` close
both cases (`b >= 1`, or `b = 0` and then `s - rho = N + R >= 2`).  `pow_one_add_le` is the Bernoulli bound for
`f_B ^ 2047`.  `ratio_K3s10`, `ratio_K3s16` : for the two tables, `6` times the bound of `Pf_tyK3_le` times the front
factor `1 + a_B th_B f_CB` is at most `6 ^ R * kappa_s ^ N`, the run part of `Phi_s`, whenever the stretch list has
sum `N + R + rho` with `R >= 1`, `R <= N`, `rho <= 2` and at least `rho` stretches of length `1`.

The numbers (s10 / s16): `K kappa A^2 r2` is about `0.644 / 0.600`, `K kappa A^2 r1^2` about `0.185 / 0.213`.  The
root kid adjacent to a kid of the slice (a long stretch holding a root kid) is not covered: it costs one more factor
`kappa_s` and needs the `xiW (S, A_s)` factor or form (b) on the other side.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl

set_option Elab.async false

/-! ### Counting the stretches of a list -/

/-- The number of stretches of length `1` (isolated heavy sites). -/
def cnt1 : List ℕ → ℕ
  | [] => 0
  | L :: l => (if L = 1 then 1 else 0) + cnt1 l

/-- The number of stretches of length other than `1`. -/
def cntBig : List ℕ → ℕ
  | [] => 0
  | L :: l => (if L = 1 then 0 else 1) + cntBig l

theorem sum_eq_cnt1 : ∀ l : List ℕ, (∀ L ∈ l, 1 ≤ L) → cntBig l = 0 → l.sum = cnt1 l
  | [], _, _ => rfl
  | L :: l, h, hb => by
    simp only [cntBig] at hb
    simp only [List.sum_cons, cnt1]
    have hL : L = 1 := by
      by_contra hc
      rw [if_neg hc] at hb
      omega
    rw [if_pos hL] at hb ⊢
    rw [hL, sum_eq_cnt1 l (fun x hx => h x (List.mem_cons_of_mem L hx)) (by omega)]

theorem list_prod_le_of_le : ∀ (l : List ℕ) (g h : ℕ → ℚ), (∀ L ∈ l, 0 ≤ g L) → (∀ L ∈ l, g L ≤ h L) →
    (l.map g).prod ≤ (l.map h).prod
  | [], _, _, _, _ => le_refl 1
  | L :: l, g, h, hg, hgh => by
    simp only [List.map_cons, List.prod_cons]
    have h1 := hgh L (List.mem_cons_self ..)
    have hg0 := hg L (List.mem_cons_self ..)
    have ih := list_prod_le_of_le l g h (fun x hx => hg x (List.mem_cons_of_mem L hx))
      (fun x hx => hgh x (List.mem_cons_of_mem L hx))
    have hp0 : 0 ≤ (l.map g).prod := by
      apply list_prod_nonneg
      intro x hx
      rw [List.mem_map] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      exact hg y (List.mem_cons_of_mem L hy)
    exact mul_le_mul h1 ih hp0 (le_trans hg0 h1)

theorem list_prod_pow_ite (x r1 r2 : ℚ) : ∀ l : List ℕ,
    (l.map fun L => x ^ L * (if L = 1 then r1 else r2)).prod = x ^ l.sum * (r1 ^ cnt1 l * r2 ^ cntBig l)
  | [] => by simp [cnt1, cntBig]
  | L :: l => by
    rw [List.map_cons, List.prod_cons, list_prod_pow_ite x r1 r2 l, List.sum_cons]
    simp only [cnt1, cntBig]
    by_cases h : L = 1
    · simp only [h, if_true]
      ring
    · simp only [h, if_false]
      ring

/-- A crude Bernoulli bound: `(1 + x) ^ n <= 1 + 2 n x` while `2 n x <= 1`. -/
theorem pow_one_add_le (x : ℚ) (hx : 0 ≤ x) : ∀ n : ℕ, 2 * (n : ℚ) * x ≤ 1 → (1 + x) ^ n ≤ 1 + 2 * (n : ℚ) * x
  | 0, _ => by simp
  | n + 1, h => by
    push_cast at h
    have h' : 2 * (n : ℚ) * x ≤ 1 := by linarith
    have ih := pow_one_add_le x hx n h'
    rw [pow_succ]
    push_cast
    calc (1 + x) ^ n * (1 + x) ≤ (1 + 2 * (n : ℚ) * x) * (1 + x) := mul_le_mul_of_nonneg_right ih (by linarith)
      _ = 1 + 2 * ((n : ℚ) + 1) * x - x * (1 - 2 * (n : ℚ) * x) := by ring
      _ ≤ 1 + 2 * ((n : ℚ) + 1) * x := by nlinarith

/-! ### The ratio on the list of stretches -/

/-- The core inequality of the ratio accounting, in the exponents: `R` runs, `rho <= 2` isolated root kids,
`s` isolated heavy sites (at least `rho`), `b` long stretches.  Each isolated site beyond the root kids costs
`r1 = A / kappa`, each long stretch `r2`, each run gains `6 / kappa`; `K` is the background factor. -/
theorem ratio_core (kap A r1 r2 K : ℚ) (hkap : 0 ≤ kap) (hA1 : 1 ≤ A) (hr1 : 0 ≤ r1) (hr11 : r1 ≤ 1) (hr2 : 0 ≤ r2)
    (hr21 : r2 ≤ 1) (hk6 : kap ≤ 6) (hK : 0 ≤ K) (hnum1 : K * kap * A ^ 2 * r2 ≤ 1) (hnum2 : K * kap * A ^ 2 * r1 ^ 2 ≤ 1)
    (hA : kap * r1 = A) (s b R rho : ℕ) (hR : 1 ≤ R) (hrho2 : rho ≤ 2) (hrho : rho ≤ s) (hcase : 1 ≤ b ∨ rho + 2 ≤ s) :
    6 * K * (kap ^ (R + rho) * (r1 ^ s * r2 ^ b)) ≤ 6 ^ R := by
  obtain ⟨t, rfl⟩ : ∃ t, s = rho + t := ⟨s - rho, by omega⟩
  obtain ⟨R', rfl⟩ : ∃ R', R = R' + 1 := ⟨R - 1, by omega⟩
  have hA0 : 0 ≤ A := le_trans zero_le_one hA1
  -- the tail factor `r1 ^ t * r2 ^ b` is at most `T`, with `K kap A^2 T <= 1`
  obtain ⟨T, hT0, hT, hnumT⟩ : ∃ T : ℚ, 0 ≤ T ∧ r1 ^ t * r2 ^ b ≤ T ∧ K * kap * A ^ 2 * T ≤ 1 := by
    rcases hcase with hb | ht
    · refine ⟨r2, hr2, ?_, hnum1⟩
      calc r1 ^ t * r2 ^ b ≤ 1 * r2 := mul_le_mul (pow_le_one₀ hr1 hr11) (pow_le_of_le_one hr2 hr21 (by omega))
            (pow_nonneg hr2 b) zero_le_one
        _ = r2 := one_mul r2
    · refine ⟨r1 ^ 2, pow_nonneg hr1 2, ?_, hnum2⟩
      calc r1 ^ t * r2 ^ b ≤ r1 ^ 2 * 1 := mul_le_mul (pow_le_pow_of_le_one hr1 hr11 (by omega)) (pow_le_one₀ hr2 hr21)
            (pow_nonneg hr2 b) (pow_nonneg hr1 2)
        _ = r1 ^ 2 := mul_one _
  have e : kap ^ (R' + 1 + rho) * (r1 ^ (rho + t) * r2 ^ b) = kap ^ R' * (kap * ((kap * r1) ^ rho * (r1 ^ t * r2 ^ b))) := by
    ring
  rw [e, hA]
  have h1 : kap ^ R' ≤ 6 ^ R' := pow_le_pow_left₀ hkap hk6 R'
  have h2 : A ^ rho ≤ A ^ 2 := pow_le_pow_right₀ hA1 hrho2
  have hAr0 : 0 ≤ A ^ rho := pow_nonneg hA0 rho
  have htail0 : 0 ≤ r1 ^ t * r2 ^ b := mul_nonneg (pow_nonneg hr1 t) (pow_nonneg hr2 b)
  calc 6 * K * (kap ^ R' * (kap * (A ^ rho * (r1 ^ t * r2 ^ b))))
      ≤ 6 * K * (6 ^ R' * (kap * (A ^ 2 * T))) := by
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) hK)
        apply mul_le_mul h1 _ (mul_nonneg hkap (mul_nonneg hAr0 htail0)) (pow_nonneg (by norm_num) R')
        apply mul_le_mul_of_nonneg_left _ hkap
        exact mul_le_mul h2 hT htail0 (pow_nonneg hA0 2)
    _ = 6 ^ (R' + 1) * (K * kap * A ^ 2 * T) := by ring
    _ ≤ 6 ^ (R' + 1) * 1 := mul_le_mul_of_nonneg_left hnumT (pow_nonneg (by norm_num) _)
    _ = 6 ^ (R' + 1) := mul_one _

theorem blockProdK3_one (tb : CertTable TyK3) : blockProdK3 tb 1 = tb.f ((2 : Fin 40), (0 : Fin 13)) := by
  simp only [blockProdK3, List.range_one, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, fKd]
  congr 2 <;> first | rfl | (apply Fin.ext; simp)

/-! ### The table constants -/

theorem K3s10_f_one : ∀ t : TyK3, 1 ≤ certTblK3s10.f t := by decide +kernel
theorem K3s16_f_one : ∀ t : TyK3, 1 ≤ certTblK3s16.f t := by decide +kernel

theorem K3s10_f_B : certTblK3s10.f ((0 : Fin 40), (0 : Fin 13)) = 1 + 3 / 1000000000 := by decide +kernel
theorem K3s10_f_BK : certTblK3s10.f ((35 : Fin 40), (0 : Fin 13)) = 25000397 / 25000000 := by decide +kernel
theorem K3s10_f_Bp : certTblK3s10.f ((38 : Fin 40), (0 : Fin 13)) = 500000697 / 500000000 := by decide +kernel
theorem K3s10_th_B : certTblK3s10.th ((0 : Fin 40), (0 : Fin 13)) = 1000016129 / 1000000000 := by decide +kernel
theorem K3s10_act_B' : certTblK3s10.act ((0 : Fin 40), (0 : Fin 13)) = 4031 / 250000000 := by decide +kernel
theorem K3s10_f_CB : certTblK3s10.f cbK3 = 100001 / 100000 := by unfold cbK3; decide +kernel
theorem K3s10_f_K0 : certTblK3s10.f ((2 : Fin 40), (0 : Fin 13)) = 1000086111 / 1000000000 := by decide +kernel

theorem K3s16_f_B : certTblK3s16.f ((0 : Fin 40), (0 : Fin 13)) = 1 + 3 / 1000000000 := by decide +kernel
theorem K3s16_f_BK : certTblK3s16.f ((35 : Fin 40), (0 : Fin 13)) = 1000000193 / 1000000000 := by decide +kernel
theorem K3s16_f_Bp : certTblK3s16.f ((38 : Fin 40), (0 : Fin 13)) = 50000001 / 50000000 := by decide +kernel
theorem K3s16_th_B : certTblK3s16.th ((0 : Fin 40), (0 : Fin 13)) = 1000000203 / 1000000000 := by decide +kernel
theorem K3s16_act_B' : certTblK3s16.act ((0 : Fin 40), (0 : Fin 13)) = 1 / 5000000 := by decide +kernel
theorem K3s16_f_CB : certTblK3s16.f cbK3 = 100001 / 100000 := by unfold cbK3; decide +kernel
theorem K3s16_f_K0 : certTblK3s16.f ((2 : Fin 40), (0 : Fin 13)) = 1000001893 / 1000000000 := by decide +kernel

/-! ### The ratio for the two tables -/

/-- The ratio (R) for a stage-1 line at s10: the list `bl` of the maximal heavy stretches (sum `card H = N + R + rho`,
`N` the total run length, `R >= 1` the number of runs, `rho <= 2` root kids not kids of the slice, each of them an isolated
stretch) gives `Xi = 6` times the upper bound of `Pf_tyK3_le` with the front factor at most `6 ^ R * kappa_10 ^ N`, the
run part of `Phi_s`. -/
theorem ratio_K3s10 (bl : List ℕ) (hpos : ∀ L ∈ bl, 1 ≤ L) (N R rho : ℕ) (hsum : bl.sum ≤ N + R + rho)
    (hsum2 : rho + 2 ≤ bl.sum)
    (hR : 1 ≤ R) (hN : R ≤ N) (hrho2 : rho ≤ 2) (hrho : rho ≤ cnt1 bl) :
    6 * (certTblK3s10.f ((0 : Fin 40), (0 : Fin 13)) ^ 2047 * certTblK3s10.f ((38 : Fin 40), (0 : Fin 13)) *
      (bl.map (fun L => certTblK3s10.f ((35 : Fin 40), (0 : Fin 13)) * blockProdK3 certTblK3s10 L)).prod) *
      (1 + certTblK3s10.act ((0 : Fin 40), (0 : Fin 13)) * certTblK3s10.th ((0 : Fin 40), (0 : Fin 13)) *
        certTblK3s10.f cbK3) ≤ 6 ^ R * kapK10 ^ N := by
  rw [K3s10_f_B, K3s10_f_Bp, K3s10_f_BK, K3s10_act_B', K3s10_th_B, K3s10_f_CB]
  have hkap0 : (0 : ℚ) ≤ kapK10 := by unfold kapK10; norm_num
  -- per stretch
  have hel : ∀ L ∈ bl, (25000397 / 25000000 : ℚ) * blockProdK3 certTblK3s10 L ≤
      kapK10 ^ L * (if L = 1 then (25000397 / 25000000 : ℚ) * (1000086111 / 1000000000) / kapK10
        else (25000397 / 25000000 : ℚ) * (347 / 100) / kapK10 ^ 2) := by
    intro L hL
    by_cases hL1 : L = 1
    · subst hL1
      rw [if_pos rfl, blockProdK3_one, K3s10_f_K0]
      unfold kapK10
      norm_num
    · rw [if_neg hL1]
      obtain ⟨L', rfl⟩ : ∃ L', L = L' + 2 := ⟨L - 2, by have := hpos L hL; omega⟩
      have hb := blockProdK3_le10 (L' + 2) (by omega)
      rw [show L' + 2 - 2 = L' by omega] at hb
      calc (25000397 / 25000000 : ℚ) * blockProdK3 certTblK3s10 (L' + 2)
          ≤ (25000397 / 25000000 : ℚ) * ((347 / 100) * kapK10 ^ L') := mul_le_mul_of_nonneg_left hb (by norm_num)
        _ = kapK10 ^ (L' + 2) * ((25000397 / 25000000 : ℚ) * (347 / 100) / kapK10 ^ 2) := by
          unfold kapK10
          ring
  have hprod := list_prod_le_of_le bl _ _
    (fun L _ => mul_nonneg (by norm_num) (blockProdK3_nonneg _ K3s10_f_one L)) hel
  rw [list_prod_pow_ite] at hprod
  have hk1 : (1 : ℚ) ≤ kapK10 := by unfold kapK10; norm_num
  have hpow : kapK10 ^ bl.sum ≤ kapK10 ^ (R + rho) * kapK10 ^ N := by
    rw [← pow_add]
    exact pow_le_pow_right₀ hk1 (by omega)
  have hprod' := le_trans hprod (mul_le_mul_of_nonneg_right hpow (by unfold kapK10; positivity))
  have hprod0 : 0 ≤ (bl.map (fun L => (25000397 / 25000000 : ℚ) * blockProdK3 certTblK3s10 L)).prod := by
    apply list_prod_nonneg
    intro x hx
    rw [List.mem_map] at hx
    obtain ⟨L, _, rfl⟩ := hx
    exact mul_nonneg (by norm_num) (blockProdK3_nonneg _ K3s10_f_one L)
  have hB := pow_one_add_le (3 / 1000000000) (by norm_num) 2047 (by norm_num)
  have hcase : 1 ≤ cntBig bl ∨ rho + 2 ≤ cnt1 bl := by
    by_cases hb : cntBig bl = 0
    · right
      have := sum_eq_cnt1 bl hpos hb
      omega
    · left
      omega
  have hcore := ratio_core kapK10 ((25000397 / 25000000 : ℚ) * (1000086111 / 1000000000))
    ((25000397 / 25000000 : ℚ) * (1000086111 / 1000000000) / kapK10)
    ((25000397 / 25000000 : ℚ) * (347 / 100) / kapK10 ^ 2)
    ((1 + 2 * ((2047 : ℕ) : ℚ) * (3 / 1000000000)) * (500000697 / 500000000) *
      (1 + 4031 / 250000000 * (1000016129 / 1000000000) * (100001 / 100000)))
    hkap0 (by norm_num) (by unfold kapK10; norm_num) (by unfold kapK10; norm_num) (by unfold kapK10; norm_num)
    (by unfold kapK10; norm_num) (by unfold kapK10; norm_num) (by norm_num) (by unfold kapK10; norm_num)
    (by unfold kapK10; norm_num) (by unfold kapK10; ring) (cnt1 bl) (cntBig bl) R rho hR hrho2 hrho hcase
  have hW0 : (0 : ℚ) ≤ 1 + 4031 / 250000000 * (1000016129 / 1000000000) * (100001 / 100000) := by norm_num
  calc 6 * ((1 + 3 / 1000000000 : ℚ) ^ 2047 * (500000697 / 500000000) *
        (bl.map (fun L => (25000397 / 25000000 : ℚ) * blockProdK3 certTblK3s10 L)).prod) *
        (1 + 4031 / 250000000 * (1000016129 / 1000000000) * (100001 / 100000))
      = 6 * ((1 + 3 / 1000000000 : ℚ) ^ 2047 * (500000697 / 500000000) *
          (1 + 4031 / 250000000 * (1000016129 / 1000000000) * (100001 / 100000))) *
          (bl.map (fun L => (25000397 / 25000000 : ℚ) * blockProdK3 certTblK3s10 L)).prod := by ring
    _ ≤ 6 * ((1 + 2 * ((2047 : ℕ) : ℚ) * (3 / 1000000000)) * (500000697 / 500000000) *
          (1 + 4031 / 250000000 * (1000016129 / 1000000000) * (100001 / 100000))) *
          (kapK10 ^ (R + rho) * kapK10 ^ N *
            (((25000397 / 25000000 : ℚ) * (1000086111 / 1000000000) / kapK10) ^ cnt1 bl *
              ((25000397 / 25000000 : ℚ) * (347 / 100) / kapK10 ^ 2) ^ cntBig bl)) := by
        refine mul_le_mul ?_ hprod' hprod0 ?_
        · apply mul_le_mul_of_nonneg_left _ (by norm_num)
          apply mul_le_mul_of_nonneg_right _ hW0
          exact mul_le_mul_of_nonneg_right hB (by norm_num)
        · apply mul_nonneg (by norm_num)
          apply mul_nonneg _ hW0
          apply mul_nonneg _ (by norm_num)
          push_cast
          norm_num
    _ = 6 * ((1 + 2 * ((2047 : ℕ) : ℚ) * (3 / 1000000000)) * (500000697 / 500000000) *
          (1 + 4031 / 250000000 * (1000016129 / 1000000000) * (100001 / 100000))) *
          (kapK10 ^ (R + rho) *
            (((25000397 / 25000000 : ℚ) * (1000086111 / 1000000000) / kapK10) ^ cnt1 bl *
              ((25000397 / 25000000 : ℚ) * (347 / 100) / kapK10 ^ 2) ^ cntBig bl)) * kapK10 ^ N := by ring
    _ ≤ 6 ^ R * kapK10 ^ N := mul_le_mul_of_nonneg_right hcore (pow_nonneg hkap0 N)

/-- The ratio (R) for a stage-1 line at s16: the list `bl` of the maximal heavy stretches (sum `card H = N + R + rho`,
`N` the total run length, `R >= 1` the number of runs, `rho <= 2` root kids not kids of the slice, each of them an isolated
stretch) gives `Xi = 6` times the upper bound of `Pf_tyK3_le` with the front factor at most `6 ^ R * kappa_16 ^ N`, the
run part of `Phi_s`. -/
theorem ratio_K3s16 (bl : List ℕ) (hpos : ∀ L ∈ bl, 1 ≤ L) (N R rho : ℕ) (hsum : bl.sum ≤ N + R + rho)
    (hsum2 : rho + 2 ≤ bl.sum)
    (hR : 1 ≤ R) (hN : R ≤ N) (hrho2 : rho ≤ 2) (hrho : rho ≤ cnt1 bl) :
    6 * (certTblK3s16.f ((0 : Fin 40), (0 : Fin 13)) ^ 2047 * certTblK3s16.f ((38 : Fin 40), (0 : Fin 13)) *
      (bl.map (fun L => certTblK3s16.f ((35 : Fin 40), (0 : Fin 13)) * blockProdK3 certTblK3s16 L)).prod) *
      (1 + certTblK3s16.act ((0 : Fin 40), (0 : Fin 13)) * certTblK3s16.th ((0 : Fin 40), (0 : Fin 13)) *
        certTblK3s16.f cbK3) ≤ 6 ^ R * kapK16 ^ N := by
  rw [K3s16_f_B, K3s16_f_Bp, K3s16_f_BK, K3s16_act_B', K3s16_th_B, K3s16_f_CB]
  have hkap0 : (0 : ℚ) ≤ kapK16 := by unfold kapK16; norm_num
  -- per stretch
  have hel : ∀ L ∈ bl, (1000000193 / 1000000000 : ℚ) * blockProdK3 certTblK3s16 L ≤
      kapK16 ^ L * (if L = 1 then (1000000193 / 1000000000 : ℚ) * (1000001893 / 1000000000) / kapK16
        else (1000000193 / 1000000000 : ℚ) * (141 / 50) / kapK16 ^ 2) := by
    intro L hL
    by_cases hL1 : L = 1
    · subst hL1
      rw [if_pos rfl, blockProdK3_one, K3s16_f_K0]
      unfold kapK16
      norm_num
    · rw [if_neg hL1]
      obtain ⟨L', rfl⟩ : ∃ L', L = L' + 2 := ⟨L - 2, by have := hpos L hL; omega⟩
      have hb := blockProdK3_le16 (L' + 2) (by omega)
      rw [show L' + 2 - 2 = L' by omega] at hb
      calc (1000000193 / 1000000000 : ℚ) * blockProdK3 certTblK3s16 (L' + 2)
          ≤ (1000000193 / 1000000000 : ℚ) * ((141 / 50) * kapK16 ^ L') := mul_le_mul_of_nonneg_left hb (by norm_num)
        _ = kapK16 ^ (L' + 2) * ((1000000193 / 1000000000 : ℚ) * (141 / 50) / kapK16 ^ 2) := by
          unfold kapK16
          ring
  have hprod := list_prod_le_of_le bl _ _
    (fun L _ => mul_nonneg (by norm_num) (blockProdK3_nonneg _ K3s16_f_one L)) hel
  rw [list_prod_pow_ite] at hprod
  have hk1 : (1 : ℚ) ≤ kapK16 := by unfold kapK16; norm_num
  have hpow : kapK16 ^ bl.sum ≤ kapK16 ^ (R + rho) * kapK16 ^ N := by
    rw [← pow_add]
    exact pow_le_pow_right₀ hk1 (by omega)
  have hprod' := le_trans hprod (mul_le_mul_of_nonneg_right hpow (by unfold kapK16; positivity))
  have hprod0 : 0 ≤ (bl.map (fun L => (1000000193 / 1000000000 : ℚ) * blockProdK3 certTblK3s16 L)).prod := by
    apply list_prod_nonneg
    intro x hx
    rw [List.mem_map] at hx
    obtain ⟨L, _, rfl⟩ := hx
    exact mul_nonneg (by norm_num) (blockProdK3_nonneg _ K3s16_f_one L)
  have hB := pow_one_add_le (3 / 1000000000) (by norm_num) 2047 (by norm_num)
  have hcase : 1 ≤ cntBig bl ∨ rho + 2 ≤ cnt1 bl := by
    by_cases hb : cntBig bl = 0
    · right
      have := sum_eq_cnt1 bl hpos hb
      omega
    · left
      omega
  have hcore := ratio_core kapK16 ((1000000193 / 1000000000 : ℚ) * (1000001893 / 1000000000))
    ((1000000193 / 1000000000 : ℚ) * (1000001893 / 1000000000) / kapK16)
    ((1000000193 / 1000000000 : ℚ) * (141 / 50) / kapK16 ^ 2)
    ((1 + 2 * ((2047 : ℕ) : ℚ) * (3 / 1000000000)) * (50000001 / 50000000) *
      (1 + 1 / 5000000 * (1000000203 / 1000000000) * (100001 / 100000)))
    hkap0 (by norm_num) (by unfold kapK16; norm_num) (by unfold kapK16; norm_num) (by unfold kapK16; norm_num)
    (by unfold kapK16; norm_num) (by unfold kapK16; norm_num) (by norm_num) (by unfold kapK16; norm_num)
    (by unfold kapK16; norm_num) (by unfold kapK16; ring) (cnt1 bl) (cntBig bl) R rho hR hrho2 hrho hcase
  have hW0 : (0 : ℚ) ≤ 1 + 1 / 5000000 * (1000000203 / 1000000000) * (100001 / 100000) := by norm_num
  calc 6 * ((1 + 3 / 1000000000 : ℚ) ^ 2047 * (50000001 / 50000000) *
        (bl.map (fun L => (1000000193 / 1000000000 : ℚ) * blockProdK3 certTblK3s16 L)).prod) *
        (1 + 1 / 5000000 * (1000000203 / 1000000000) * (100001 / 100000))
      = 6 * ((1 + 3 / 1000000000 : ℚ) ^ 2047 * (50000001 / 50000000) *
          (1 + 1 / 5000000 * (1000000203 / 1000000000) * (100001 / 100000))) *
          (bl.map (fun L => (1000000193 / 1000000000 : ℚ) * blockProdK3 certTblK3s16 L)).prod := by ring
    _ ≤ 6 * ((1 + 2 * ((2047 : ℕ) : ℚ) * (3 / 1000000000)) * (50000001 / 50000000) *
          (1 + 1 / 5000000 * (1000000203 / 1000000000) * (100001 / 100000))) *
          (kapK16 ^ (R + rho) * kapK16 ^ N *
            (((1000000193 / 1000000000 : ℚ) * (1000001893 / 1000000000) / kapK16) ^ cnt1 bl *
              ((1000000193 / 1000000000 : ℚ) * (141 / 50) / kapK16 ^ 2) ^ cntBig bl)) := by
        refine mul_le_mul ?_ hprod' hprod0 ?_
        · apply mul_le_mul_of_nonneg_left _ (by norm_num)
          apply mul_le_mul_of_nonneg_right _ hW0
          exact mul_le_mul_of_nonneg_right hB (by norm_num)
        · apply mul_nonneg (by norm_num)
          apply mul_nonneg _ hW0
          apply mul_nonneg _ (by norm_num)
          push_cast
          norm_num
    _ = 6 * ((1 + 2 * ((2047 : ℕ) : ℚ) * (3 / 1000000000)) * (50000001 / 50000000) *
          (1 + 1 / 5000000 * (1000000203 / 1000000000) * (100001 / 100000))) *
          (kapK16 ^ (R + rho) *
            (((1000000193 / 1000000000 : ℚ) * (1000001893 / 1000000000) / kapK16) ^ cnt1 bl *
              ((1000000193 / 1000000000 : ℚ) * (141 / 50) / kapK16 ^ 2) ^ cntBig bl)) * kapK16 ^ N := by ring
    _ ≤ 6 ^ R * kapK16 ^ N := mul_le_mul_of_nonneg_right hcore (pow_nonneg hkap0 N)

#print axioms sum_eq_cnt1
#print axioms list_prod_le_of_le
#print axioms list_prod_pow_ite
#print axioms pow_one_add_le
#print axioms ratio_core
#print axioms K3s10_f_one
#print axioms ratio_K3s10
#print axioms K3s16_f_one
#print axioms ratio_K3s16

end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
