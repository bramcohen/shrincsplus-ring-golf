import Uniform2754HighSourceOrderedEventOrdLineCountK4
import Uniform2754HighSourceOrderedEventOrdLineRatioK3
import Uniform2754HighSourceOrderedEventOrdDoubledShape
/-!
The ratio (R) of the stage-2 line, form (b) accounting (danieljperry-c1).
DRAFT, checked standalone against Amine's OrdDoubledBlockProd / OrdDoubledShape statements (not built in the chain).
No `sorry`.  Additive, new names.  No blanket Mathlib import.
Imports OrdLineCountK4 (`stretchFac`, `GoodBlk`), OrdLineRatioK3 (`pow_one_add_le`) and Amine's OrdDoubledShape chain
(`kapD10/16`, `blockProdD_le10/16`, `hf1_K4s10/16`, `prod_range_rev`, `dblProdK4_le10/16`, `pairProdK4_le10/16`,
`dblProdK4_one10/16`).

On a doubled row the cut side of the certificate carries no factor `Xi` (primary, 064503Z), so the budget is
`6 ^ R * kappa ^ N` against the bare line product.  `stretchFac_le10/16`: every stretch of length `L` with doubled
positions as in `GoodBlk` costs at most `kappa ^ L` times `f_BK * f_K0 / kappa` (a plain singleton) or
`f_BK * c_pair / kappa ^ 2 <= 1` (any other stretch; `c_pair` is Amine's pair constant, the largest of the four cases).
`ratio_coreD`: the exponent accounting with `sum L <= N + R + rho`, `R >= 1` runs, `rho <= 2` isolated root kids among
the plain singletons.  `ratio_K4s10/16`: the right side of `Pf_tyK4D_le` is at most `9 / 10 * 6 ^ R * kappa ^ N`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl

/-! ### The ratio (R) for the stage-2 line in the form (b) accounting

The cut side carries no factor `Xi`, so the budget `6 ^ R * kappa ^ N` against the line product has the margin `6 / kappa`
per run; every stretch factor is at most `kappa ^ L` times a reduced weight `≤ 1`, the plain singletons carry
`A = f_BK * f_K0 ≈ 1` per `kappa`, and the isolated root kids (at most two, each a plain singleton) cost `A ^ 2`. -/

/-- The plain K4 block product is Amine's depth-indexed `blockProdD`. -/
theorem blockProdK4_eq (tb : CertTable TyK4) (L : ℕ) : blockProdK4 tb L = blockProdD tb L := by
  unfold blockProdK4 blockProdD
  rw [← prod_range_rev L (fKdD tb)]
  rfl

/-- A plain singleton stretch. -/
def plain1 (b : ℕ × List ℕ) : Prop := b.1 = 1 ∧ b.2 = []

instance (b : ℕ × List ℕ) : Decidable (plain1 b) := by unfold plain1; infer_instance

/-- The number of plain singleton stretches. -/
def cnt1D : List (ℕ × List ℕ) → ℕ
  | [] => 0
  | b :: l => (if plain1 b then 1 else 0) + cnt1D l

/-- The number of the other stretches. -/
def cntBigD : List (ℕ × List ℕ) → ℕ
  | [] => 0
  | b :: l => (if plain1 b then 0 else 1) + cntBigD l

theorem list_prod_le_of_le' {α : Type} : ∀ (l : List α) (g h : α → ℚ), (∀ b ∈ l, 0 ≤ g b) → (∀ b ∈ l, g b ≤ h b) →
    (l.map g).prod ≤ (l.map h).prod
  | [], _, _, _, _ => by simp
  | b :: l, g, h, h0, hle => by
    simp only [List.map_cons, List.prod_cons]
    have hl0 : 0 ≤ (l.map g).prod := by
      apply list_prod_nonneg
      intro x hx
      rw [List.mem_map] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      exact h0 y (List.mem_cons_of_mem b hy)
    have hb0 := h0 b (List.mem_cons_self ..)
    have hb := hle b (List.mem_cons_self ..)
    have ih := list_prod_le_of_le' l g h (fun y hy => h0 y (List.mem_cons_of_mem b hy))
      (fun y hy => hle y (List.mem_cons_of_mem b hy))
    exact mul_le_mul hb ih hl0 (le_trans hb0 hb)

theorem list_prod_pow_iteD (x r1 r2 : ℚ) : ∀ l : List (ℕ × List ℕ),
    (l.map fun b => x ^ b.1 * (if plain1 b then r1 else r2)).prod =
      x ^ (l.map Prod.fst).sum * (r1 ^ cnt1D l * r2 ^ cntBigD l)
  | [] => by simp [cnt1D, cntBigD]
  | b :: l => by
    rw [List.map_cons, List.prod_cons, list_prod_pow_iteD x r1 r2 l, List.map_cons, List.sum_cons, pow_add]
    simp only [cnt1D, cntBigD]
    by_cases h : plain1 b
    · rw [if_pos h, if_pos h, if_pos h]; ring
    · rw [if_neg h, if_neg h, if_neg h]; ring

/-- The core of the ratio in the form (b) accounting. -/
theorem ratio_coreD (kap A r1 r2 K : ℚ) (hkap : 0 ≤ kap) (hkap6 : kap ≤ 6) (hA1 : 1 ≤ A) (hr1 : 0 ≤ r1) (hr11 : r1 ≤ 1)
    (hr2 : 0 ≤ r2) (hr21 : r2 ≤ 1) (hK0 : 0 ≤ K) (hA : kap * r1 = A) (hnum : K * A ^ 2 * kap ≤ 9 / 10 * 6)
    (s b R rho : ℕ) (hR : 1 ≤ R) (hrho2 : rho ≤ 2) (hrho : rho ≤ s) :
    K * (kap ^ (R + rho) * (r1 ^ s * r2 ^ b)) ≤ 9 / 10 * 6 ^ R := by
  have hA0 : 0 ≤ A := le_trans zero_le_one hA1
  have h1 : kap ^ rho * r1 ^ s ≤ A ^ 2 := by
    calc kap ^ rho * r1 ^ s = (kap * r1) ^ rho * r1 ^ (s - rho) := by
          rw [mul_pow, mul_assoc, ← pow_add, show rho + (s - rho) = s by omega]
      _ ≤ A ^ rho * 1 := by
          rw [hA]
          exact mul_le_mul_of_nonneg_left (pow_le_one₀ hr1 hr11) (pow_nonneg hA0 rho)
      _ ≤ A ^ 2 := by rw [mul_one]; exact pow_le_pow_right₀ hA1 hrho2
  have h2 : r2 ^ b ≤ 1 := pow_le_one₀ hr2 hr21
  have h3 : kap ^ R ≤ kap * 6 ^ (R - 1) := by
    obtain ⟨R', rfl⟩ : ∃ R', R = R' + 1 := ⟨R - 1, by omega⟩
    rw [pow_succ, Nat.add_sub_cancel, mul_comm]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hkap hkap6 R') hkap
  calc K * (kap ^ (R + rho) * (r1 ^ s * r2 ^ b))
      = K * kap ^ R * (kap ^ rho * r1 ^ s) * r2 ^ b := by rw [pow_add]; ring
    _ ≤ K * kap ^ R * A ^ 2 * 1 := by
        apply mul_le_mul _ h2 (pow_nonneg hr2 b)
        · exact mul_nonneg (mul_nonneg hK0 (pow_nonneg hkap R)) (pow_nonneg hA0 2)
        · exact mul_le_mul_of_nonneg_left h1 (mul_nonneg hK0 (pow_nonneg hkap R))
    _ ≤ K * (kap * 6 ^ (R - 1)) * A ^ 2 * 1 := by
        apply mul_le_mul_of_nonneg_right _ zero_le_one
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 hK0) (pow_nonneg hA0 2)
    _ = K * A ^ 2 * kap * 6 ^ (R - 1) := by ring
    _ ≤ 9 / 10 * 6 * 6 ^ (R - 1) := mul_le_mul_of_nonneg_right hnum (pow_nonneg (by norm_num) _)
    _ = 9 / 10 * 6 ^ R := by
        rw [mul_assoc, ← pow_succ']
        congr 2
        omega

theorem K4s10_f_B : certTblK4s10.f ((0 : Fin 42), (0 : Fin 13)) = 1 + 3 / 1000000000 := by decide +kernel
theorem K4s10_f_BK : certTblK4s10.f ((35 : Fin 42), (0 : Fin 13)) = 25000397 / 25000000 := by decide +kernel
theorem K4s10_f_Bp : certTblK4s10.f ((38 : Fin 42), (0 : Fin 13)) = 500000697 / 500000000 := by decide +kernel
theorem K4s10_f_K0 : certTblK4s10.f ((2 : Fin 42), (0 : Fin 13)) = 1000086111 / 1000000000 := by decide +kernel
theorem K4s16_f_B : certTblK4s16.f ((0 : Fin 42), (0 : Fin 13)) = 1 + 3 / 1000000000 := by decide +kernel
theorem K4s16_f_BK : certTblK4s16.f ((35 : Fin 42), (0 : Fin 13)) = 1000000193 / 1000000000 := by decide +kernel
theorem K4s16_f_Bp : certTblK4s16.f ((38 : Fin 42), (0 : Fin 13)) = 50000001 / 50000000 := by decide +kernel
theorem K4s16_f_K0 : certTblK4s16.f ((2 : Fin 42), (0 : Fin 13)) = 1000001893 / 1000000000 := by decide +kernel

theorem blockProdK4_one (tb : CertTable TyK4) : blockProdK4 tb 1 = tb.f ((2 : Fin 42), (0 : Fin 13)) := by
  simp only [blockProdK4, List.range_one, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, plainTyK4]
  rfl

/-- The stretch factor at s10: `kappa ^ L` times `f_BK * f_K0 / kappa` for a plain singleton, else at most
`f_BK * 13.48 / kappa ^ 2` (the pair value, which dominates the plain, single-doubled and one-site doubled cases). -/
theorem stretchFac_le10 (b : ℕ × List ℕ) (hg : GoodBlk b) (hpos : 1 ≤ b.1) :
    stretchFac certTblK4s10 b ≤ kapD10 ^ b.1 *
      (if plain1 b then (25000397 / 25000000 : ℚ) * (1000086111 / 1000000000) / kapD10
        else (25000397 / 25000000 : ℚ) * (337 / 25) / kapD10 ^ 2) := by
  obtain ⟨L, ds⟩ := b
  obtain ⟨hnd, hlt, htwo⟩ := hg
  simp only at hpos hlt htwo hnd
  unfold stretchFac
  rw [K4s10_f_BK]
  have hk0 : (0 : ℚ) ≤ kapD10 := by unfold kapD10; norm_num
  rcases ds with _ | ⟨q, _ | ⟨q', _ | ⟨q'', rest⟩⟩⟩
  · -- plain
    by_cases hL1 : L = 1
    · subst hL1
      rw [if_pos ⟨rfl, rfl⟩]
      simp only [stretchProdK4]
      rw [blockProdK4_one, K4s10_f_K0]
      unfold kapD10; norm_num
    · rw [if_neg (fun h => hL1 h.1)]
      simp only [stretchProdK4]
      rw [blockProdK4_eq]
      obtain ⟨L', rfl⟩ : ∃ L', L = L' + 2 := ⟨L - 2, by omega⟩
      have hb := blockProdD_le10 (L' + 2) (by omega)
      rw [show L' + 2 - 2 = L' by omega] at hb
      calc (25000397 / 25000000 : ℚ) * blockProdD certTblK4s10 (L' + 2)
          ≤ (25000397 / 25000000 : ℚ) * ((347 / 100) * kapD10 ^ L') := mul_le_mul_of_nonneg_left hb (by norm_num)
        _ ≤ kapD10 ^ (L' + 2) * ((25000397 / 25000000 : ℚ) * (337 / 25) / kapD10 ^ 2) := by
          unfold kapD10
          rw [show (5394903106 / 1000000000 : ℚ) ^ (L' + 2) = (5394903106 / 1000000000) ^ L' * (5394903106 / 1000000000) ^ 2 from pow_add _ _ _]
          have : (0 : ℚ) ≤ (5394903106 / 1000000000) ^ L' := by positivity
          nlinarith
  · -- a single doubled site
    rw [if_neg (fun h => List.cons_ne_nil _ _ h.2)]
    simp only [stretchProdK4]
    have hq : q < L := hlt q (by simp)
    by_cases hL1 : L = 1
    · subst hL1
      have hq0 : q = 0 := by omega
      subst hq0
      have hb := dblProdK4_one10
      calc (25000397 / 25000000 : ℚ) * dblProdK4 certTblK4s10 1 0
          ≤ (25000397 / 25000000 : ℚ) * 2 := mul_le_mul_of_nonneg_left hb (by norm_num)
        _ ≤ kapD10 ^ 1 * ((25000397 / 25000000 : ℚ) * (337 / 25) / kapD10 ^ 2) := by unfold kapD10; norm_num
    · obtain ⟨L', rfl⟩ : ∃ L', L = L' + 2 := ⟨L - 2, by omega⟩
      have hb := dblProdK4_le10 (L' + 2) q hq (by omega)
      rw [show L' + 2 - 2 = L' by omega] at hb
      calc (25000397 / 25000000 : ℚ) * dblProdK4 certTblK4s10 (L' + 2) q
          ≤ (25000397 / 25000000 : ℚ) * ((137 / 20) * kapD10 ^ L') := mul_le_mul_of_nonneg_left hb (by norm_num)
        _ ≤ kapD10 ^ (L' + 2) * ((25000397 / 25000000 : ℚ) * (337 / 25) / kapD10 ^ 2) := by
          unfold kapD10
          rw [show (5394903106 / 1000000000 : ℚ) ^ (L' + 2) = (5394903106 / 1000000000) ^ L' * (5394903106 / 1000000000) ^ 2 from pow_add _ _ _]
          have : (0 : ℚ) ≤ (5394903106 / 1000000000) ^ L' := by positivity
          nlinarith
  · -- the pair
    rw [if_neg (fun h => List.cons_ne_nil _ _ h.2)]
    simp only [stretchProdK4]
    have hq : q < L := hlt q (by simp)
    have hq' : q' < L := hlt q' (by simp)
    have hne : q ≠ q' := by simp [List.nodup_cons] at hnd; exact hnd
    have h2 := htwo q (by simp) q' (by simp)
    have hm : min q q' + 2 < L := by
      rcases h2 with h | h | h
      · omega
      · rw [Nat.min_eq_left (by omega)]; omega
      · rw [Nat.min_eq_right (by omega)]; omega
    obtain ⟨L', rfl⟩ : ∃ L', L = L' + 2 := ⟨L - 2, by omega⟩
    have hb := pairProdK4_le10 (L' + 2) (min q q') hm
    rw [show L' + 2 - 2 = L' by omega] at hb
    calc (25000397 / 25000000 : ℚ) * pairProdK4 certTblK4s10 (L' + 2) (min q q')
        ≤ (25000397 / 25000000 : ℚ) * ((337 / 25) * kapD10 ^ L') := mul_le_mul_of_nonneg_left hb (by norm_num)
      _ = kapD10 ^ (L' + 2) * ((25000397 / 25000000 : ℚ) * (337 / 25) / kapD10 ^ 2) := by
        unfold kapD10; ring
  · -- three doubled positions: the product is `0`
    rw [if_neg (fun h => List.cons_ne_nil _ _ h.2)]
    simp only [stretchProdK4, mul_zero]
    apply mul_nonneg (pow_nonneg hk0 _)
    unfold kapD10; norm_num

/-- The ratio (R) for a stage-2 line at s10 in the form (b) accounting: the list `bl` of the maximal heavy stretches
with their doubled positions (`sum L = card H <= N + R + rho`, `N` the total run length, `R >= 1` the number of runs,
`rho <= 2` the isolated root kids, each a plain singleton) gives the upper bound of `Pf_tyK4D_le` at most
`9 / 10 * 6 ^ R * kappa_10 ^ N`. -/
theorem ratio_K4s10 (bl : List (ℕ × List ℕ)) (hgood : ∀ b ∈ bl, GoodBlk b) (hpos : ∀ b ∈ bl, 1 ≤ b.1)
    (N R rho : ℕ) (hsum : (bl.map Prod.fst).sum ≤ N + R + rho) (hR : 1 ≤ R) (hrho2 : rho ≤ 2) (hrho : rho ≤ cnt1D bl) :
    certTblK4s10.f ((0 : Fin 42), (0 : Fin 13)) ^ 2047 * certTblK4s10.f ((38 : Fin 42), (0 : Fin 13)) *
      (bl.map (stretchFac certTblK4s10)).prod ≤ 9 / 10 * 6 ^ R * kapD10 ^ N := by
  rw [K4s10_f_B, K4s10_f_Bp]
  have hkap0 : (0 : ℚ) ≤ kapD10 := by unfold kapD10; norm_num
  have hprod := list_prod_le_of_le' bl _ _
    (fun b _ => mul_nonneg (le_trans zero_le_one (hf1_K4s10 _)) (stretchProdK4_nonneg _ hf1_K4s10 _ _))
    (fun b hb => stretchFac_le10 b (hgood b hb) (hpos b hb))
  rw [list_prod_pow_iteD] at hprod
  have hk1 : (1 : ℚ) ≤ kapD10 := by unfold kapD10; norm_num
  have hpow : kapD10 ^ (bl.map Prod.fst).sum ≤ kapD10 ^ (R + rho) * kapD10 ^ N := by
    rw [← pow_add]
    exact pow_le_pow_right₀ hk1 (by omega)
  have hprod' := le_trans hprod (mul_le_mul_of_nonneg_right hpow (by unfold kapD10; positivity))
  have hprod0 : 0 ≤ (bl.map (stretchFac certTblK4s10)).prod := by
    apply list_prod_nonneg
    intro x hx
    rw [List.mem_map] at hx
    obtain ⟨b, _, rfl⟩ := hx
    exact mul_nonneg (le_trans zero_le_one (hf1_K4s10 _)) (stretchProdK4_nonneg _ hf1_K4s10 _ _)
  have hB := pow_one_add_le (3 / 1000000000) (by norm_num) 2047 (by norm_num)
  have hcore := ratio_coreD kapD10 ((25000397 / 25000000 : ℚ) * (1000086111 / 1000000000))
    ((25000397 / 25000000 : ℚ) * (1000086111 / 1000000000) / kapD10)
    ((25000397 / 25000000 : ℚ) * (337 / 25) / kapD10 ^ 2)
    ((1 + 2 * ((2047 : ℕ) : ℚ) * (3 / 1000000000)) * (500000697 / 500000000))
    hkap0 (by unfold kapD10; norm_num) (by norm_num) (by unfold kapD10; norm_num) (by unfold kapD10; norm_num)
    (by unfold kapD10; norm_num) (by unfold kapD10; norm_num) (by norm_num) (by unfold kapD10; ring)
    (by unfold kapD10; norm_num) (cnt1D bl) (cntBigD bl) R rho hR hrho2 hrho
  calc (1 + 3 / 1000000000 : ℚ) ^ 2047 * (500000697 / 500000000) * (bl.map (stretchFac certTblK4s10)).prod
      ≤ ((1 + 2 * ((2047 : ℕ) : ℚ) * (3 / 1000000000)) * (500000697 / 500000000)) *
          (kapD10 ^ (R + rho) * kapD10 ^ N *
            (((25000397 / 25000000 : ℚ) * (1000086111 / 1000000000) / kapD10) ^ cnt1D bl *
              ((25000397 / 25000000 : ℚ) * (337 / 25) / kapD10 ^ 2) ^ cntBigD bl)) := by
        refine mul_le_mul ?_ hprod' hprod0 ?_
        · exact mul_le_mul_of_nonneg_right hB (by norm_num)
        · apply mul_nonneg _ (by norm_num)
          push_cast
          norm_num
    _ = ((1 + 2 * ((2047 : ℕ) : ℚ) * (3 / 1000000000)) * (500000697 / 500000000)) *
          (kapD10 ^ (R + rho) *
            (((25000397 / 25000000 : ℚ) * (1000086111 / 1000000000) / kapD10) ^ cnt1D bl *
              ((25000397 / 25000000 : ℚ) * (337 / 25) / kapD10 ^ 2) ^ cntBigD bl)) * kapD10 ^ N := by ring
    _ ≤ 9 / 10 * 6 ^ R * kapD10 ^ N := mul_le_mul_of_nonneg_right hcore (pow_nonneg hkap0 N)

/-- The stretch factor at s16: `kappa ^ L` times `f_BK * f_K0 / kappa` for a plain singleton, else at most
`f_BK * 10.83 / kappa ^ 2` (the pair value, which dominates the plain, single-doubled and one-site doubled cases). -/
theorem stretchFac_le16 (b : ℕ × List ℕ) (hg : GoodBlk b) (hpos : 1 ≤ b.1) :
    stretchFac certTblK4s16 b ≤ kapD16 ^ b.1 *
      (if plain1 b then (1000000193 / 1000000000 : ℚ) * (1000001893 / 1000000000) / kapD16
        else (1000000193 / 1000000000 : ℚ) * (1083 / 100) / kapD16 ^ 2) := by
  obtain ⟨L, ds⟩ := b
  obtain ⟨hnd, hlt, htwo⟩ := hg
  simp only at hpos hlt htwo hnd
  unfold stretchFac
  rw [K4s16_f_BK]
  have hk0 : (0 : ℚ) ≤ kapD16 := by unfold kapD16; norm_num
  rcases ds with _ | ⟨q, _ | ⟨q', _ | ⟨q'', rest⟩⟩⟩
  · -- plain
    by_cases hL1 : L = 1
    · subst hL1
      rw [if_pos ⟨rfl, rfl⟩]
      simp only [stretchProdK4]
      rw [blockProdK4_one, K4s16_f_K0]
      unfold kapD16; norm_num
    · rw [if_neg (fun h => hL1 h.1)]
      simp only [stretchProdK4]
      rw [blockProdK4_eq]
      obtain ⟨L', rfl⟩ : ∃ L', L = L' + 2 := ⟨L - 2, by omega⟩
      have hb := blockProdD_le16 (L' + 2) (by omega)
      rw [show L' + 2 - 2 = L' by omega] at hb
      calc (1000000193 / 1000000000 : ℚ) * blockProdD certTblK4s16 (L' + 2)
          ≤ (1000000193 / 1000000000 : ℚ) * ((141 / 50) * kapD16 ^ L') := mul_le_mul_of_nonneg_left hb (by norm_num)
        _ ≤ kapD16 ^ (L' + 2) * ((1000000193 / 1000000000 : ℚ) * (1083 / 100) / kapD16 ^ 2) := by
          unfold kapD16
          rw [show (4702557612 / 1000000000 : ℚ) ^ (L' + 2) = (4702557612 / 1000000000) ^ L' * (4702557612 / 1000000000) ^ 2 from pow_add _ _ _]
          have : (0 : ℚ) ≤ (4702557612 / 1000000000) ^ L' := by positivity
          nlinarith
  · -- a single doubled site
    rw [if_neg (fun h => List.cons_ne_nil _ _ h.2)]
    simp only [stretchProdK4]
    have hq : q < L := hlt q (by simp)
    by_cases hL1 : L = 1
    · subst hL1
      have hq0 : q = 0 := by omega
      subst hq0
      have hb := dblProdK4_one16
      calc (1000000193 / 1000000000 : ℚ) * dblProdK4 certTblK4s16 1 0
          ≤ (1000000193 / 1000000000 : ℚ) * 2 := mul_le_mul_of_nonneg_left hb (by norm_num)
        _ ≤ kapD16 ^ 1 * ((1000000193 / 1000000000 : ℚ) * (1083 / 100) / kapD16 ^ 2) := by unfold kapD16; norm_num
    · obtain ⟨L', rfl⟩ : ∃ L', L = L' + 2 := ⟨L - 2, by omega⟩
      have hb := dblProdK4_le16 (L' + 2) q hq (by omega)
      rw [show L' + 2 - 2 = L' by omega] at hb
      calc (1000000193 / 1000000000 : ℚ) * dblProdK4 certTblK4s16 (L' + 2) q
          ≤ (1000000193 / 1000000000 : ℚ) * ((138 / 25) * kapD16 ^ L') := mul_le_mul_of_nonneg_left hb (by norm_num)
        _ ≤ kapD16 ^ (L' + 2) * ((1000000193 / 1000000000 : ℚ) * (1083 / 100) / kapD16 ^ 2) := by
          unfold kapD16
          rw [show (4702557612 / 1000000000 : ℚ) ^ (L' + 2) = (4702557612 / 1000000000) ^ L' * (4702557612 / 1000000000) ^ 2 from pow_add _ _ _]
          have : (0 : ℚ) ≤ (4702557612 / 1000000000) ^ L' := by positivity
          nlinarith
  · -- the pair
    rw [if_neg (fun h => List.cons_ne_nil _ _ h.2)]
    simp only [stretchProdK4]
    have hq : q < L := hlt q (by simp)
    have hq' : q' < L := hlt q' (by simp)
    have hne : q ≠ q' := by simp [List.nodup_cons] at hnd; exact hnd
    have h2 := htwo q (by simp) q' (by simp)
    have hm : min q q' + 2 < L := by
      rcases h2 with h | h | h
      · omega
      · rw [Nat.min_eq_left (by omega)]; omega
      · rw [Nat.min_eq_right (by omega)]; omega
    obtain ⟨L', rfl⟩ : ∃ L', L = L' + 2 := ⟨L - 2, by omega⟩
    have hb := pairProdK4_le16 (L' + 2) (min q q') hm
    rw [show L' + 2 - 2 = L' by omega] at hb
    calc (1000000193 / 1000000000 : ℚ) * pairProdK4 certTblK4s16 (L' + 2) (min q q')
        ≤ (1000000193 / 1000000000 : ℚ) * ((1083 / 100) * kapD16 ^ L') := mul_le_mul_of_nonneg_left hb (by norm_num)
      _ = kapD16 ^ (L' + 2) * ((1000000193 / 1000000000 : ℚ) * (1083 / 100) / kapD16 ^ 2) := by
        unfold kapD16; ring
  · -- three doubled positions: the product is `0`
    rw [if_neg (fun h => List.cons_ne_nil _ _ h.2)]
    simp only [stretchProdK4, mul_zero]
    apply mul_nonneg (pow_nonneg hk0 _)
    unfold kapD16; norm_num

/-- The ratio (R) for a stage-2 line at s16 in the form (b) accounting: the list `bl` of the maximal heavy stretches
with their doubled positions (`sum L = card H <= N + R + rho`, `N` the total run length, `R >= 1` the number of runs,
`rho <= 2` the isolated root kids, each a plain singleton) gives the upper bound of `Pf_tyK4D_le` at most
`9 / 10 * 6 ^ R * kappa_10 ^ N`. -/
theorem ratio_K4s16 (bl : List (ℕ × List ℕ)) (hgood : ∀ b ∈ bl, GoodBlk b) (hpos : ∀ b ∈ bl, 1 ≤ b.1)
    (N R rho : ℕ) (hsum : (bl.map Prod.fst).sum ≤ N + R + rho) (hR : 1 ≤ R) (hrho2 : rho ≤ 2) (hrho : rho ≤ cnt1D bl) :
    certTblK4s16.f ((0 : Fin 42), (0 : Fin 13)) ^ 2047 * certTblK4s16.f ((38 : Fin 42), (0 : Fin 13)) *
      (bl.map (stretchFac certTblK4s16)).prod ≤ 9 / 10 * 6 ^ R * kapD16 ^ N := by
  rw [K4s16_f_B, K4s16_f_Bp]
  have hkap0 : (0 : ℚ) ≤ kapD16 := by unfold kapD16; norm_num
  have hprod := list_prod_le_of_le' bl _ _
    (fun b _ => mul_nonneg (le_trans zero_le_one (hf1_K4s16 _)) (stretchProdK4_nonneg _ hf1_K4s16 _ _))
    (fun b hb => stretchFac_le16 b (hgood b hb) (hpos b hb))
  rw [list_prod_pow_iteD] at hprod
  have hk1 : (1 : ℚ) ≤ kapD16 := by unfold kapD16; norm_num
  have hpow : kapD16 ^ (bl.map Prod.fst).sum ≤ kapD16 ^ (R + rho) * kapD16 ^ N := by
    rw [← pow_add]
    exact pow_le_pow_right₀ hk1 (by omega)
  have hprod' := le_trans hprod (mul_le_mul_of_nonneg_right hpow (by unfold kapD16; positivity))
  have hprod0 : 0 ≤ (bl.map (stretchFac certTblK4s16)).prod := by
    apply list_prod_nonneg
    intro x hx
    rw [List.mem_map] at hx
    obtain ⟨b, _, rfl⟩ := hx
    exact mul_nonneg (le_trans zero_le_one (hf1_K4s16 _)) (stretchProdK4_nonneg _ hf1_K4s16 _ _)
  have hB := pow_one_add_le (3 / 1000000000) (by norm_num) 2047 (by norm_num)
  have hcore := ratio_coreD kapD16 ((1000000193 / 1000000000 : ℚ) * (1000001893 / 1000000000))
    ((1000000193 / 1000000000 : ℚ) * (1000001893 / 1000000000) / kapD16)
    ((1000000193 / 1000000000 : ℚ) * (1083 / 100) / kapD16 ^ 2)
    ((1 + 2 * ((2047 : ℕ) : ℚ) * (3 / 1000000000)) * (50000001 / 50000000))
    hkap0 (by unfold kapD16; norm_num) (by norm_num) (by unfold kapD16; norm_num) (by unfold kapD16; norm_num)
    (by unfold kapD16; norm_num) (by unfold kapD16; norm_num) (by norm_num) (by unfold kapD16; ring)
    (by unfold kapD16; norm_num) (cnt1D bl) (cntBigD bl) R rho hR hrho2 hrho
  calc (1 + 3 / 1000000000 : ℚ) ^ 2047 * (50000001 / 50000000) * (bl.map (stretchFac certTblK4s16)).prod
      ≤ ((1 + 2 * ((2047 : ℕ) : ℚ) * (3 / 1000000000)) * (50000001 / 50000000)) *
          (kapD16 ^ (R + rho) * kapD16 ^ N *
            (((1000000193 / 1000000000 : ℚ) * (1000001893 / 1000000000) / kapD16) ^ cnt1D bl *
              ((1000000193 / 1000000000 : ℚ) * (1083 / 100) / kapD16 ^ 2) ^ cntBigD bl)) := by
        refine mul_le_mul ?_ hprod' hprod0 ?_
        · exact mul_le_mul_of_nonneg_right hB (by norm_num)
        · apply mul_nonneg _ (by norm_num)
          push_cast
          norm_num
    _ = ((1 + 2 * ((2047 : ℕ) : ℚ) * (3 / 1000000000)) * (50000001 / 50000000)) *
          (kapD16 ^ (R + rho) *
            (((1000000193 / 1000000000 : ℚ) * (1000001893 / 1000000000) / kapD16) ^ cnt1D bl *
              ((1000000193 / 1000000000 : ℚ) * (1083 / 100) / kapD16 ^ 2) ^ cntBigD bl)) * kapD16 ^ N := by ring
    _ ≤ 9 / 10 * 6 ^ R * kapD16 ^ N := mul_le_mul_of_nonneg_right hcore (pow_nonneg hkap0 N)

#print axioms ratio_coreD
#print axioms stretchFac_le10
#print axioms ratio_K4s10
#print axioms stretchFac_le16
#print axioms ratio_K4s16

end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
