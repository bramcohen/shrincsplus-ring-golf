import Mathlib
namespace Short2755.Primary.RootGame.Alias29.External.Final2754P

/-- Finite lemma: with `R = (sum V)^2 - sum V^2`, we have `0 <= R` and
`2 c (sum d - c) <= R` whenever `0 <= d <= V` and `d <= c` on `S`. -/
theorem meanok_finite {ι : Type*} [DecidableEq ι] (S : Finset ι) (d V : ι → ℚ) (c : ℚ)
    (hc : 0 ≤ c) (hd0 : ∀ j ∈ S, 0 ≤ d j) (hdV : ∀ j ∈ S, d j ≤ V j)
    (hdc : ∀ j ∈ S, d j ≤ c) :
    0 ≤ (∑ j ∈ S, V j) ^ 2 - ∑ j ∈ S, (V j) ^ 2 ∧
    2 * c * ((∑ j ∈ S, d j) - c) ≤ (∑ j ∈ S, V j) ^ 2 - ∑ j ∈ S, (V j) ^ 2 := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    constructor
    · norm_num
    · nlinarith [mul_nonneg hc hc]
  | insert j S hj ih =>
    have hS0 : ∀ i ∈ S, 0 ≤ d i := fun i hi => hd0 i (Finset.mem_insert_of_mem hi)
    have hSV : ∀ i ∈ S, d i ≤ V i := fun i hi => hdV i (Finset.mem_insert_of_mem hi)
    have hSc : ∀ i ∈ S, d i ≤ c := fun i hi => hdc i (Finset.mem_insert_of_mem hi)
    obtain ⟨hR0, hR2⟩ := ih hS0 hSV hSc
    have hj0 : 0 ≤ d j := hd0 j (Finset.mem_insert_self j S)
    have hjV : d j ≤ V j := hdV j (Finset.mem_insert_self j S)
    have hjc : d j ≤ c := hdc j (Finset.mem_insert_self j S)
    have hsd0 : 0 ≤ ∑ i ∈ S, d i := Finset.sum_nonneg hS0
    have hsdV : ∑ i ∈ S, d i ≤ ∑ i ∈ S, V i := Finset.sum_le_sum hSV
    rw [Finset.sum_insert hj, Finset.sum_insert hj, Finset.sum_insert hj]
    set sd := ∑ i ∈ S, d i with hsd
    set sV := ∑ i ∈ S, V i with hsV
    set Q := ∑ i ∈ S, (V i) ^ 2 with hQ
    have hVj0 : 0 ≤ V j := hj0.trans hjV
    have hprod : d j * sd ≤ V j * sV := mul_le_mul hjV hsdV hsd0 hVj0
    have hVs : 0 ≤ V j * sV := mul_nonneg hVj0 (hsd0.trans hsdV)
    have hexp : (V j + sV) ^ 2 - ((V j) ^ 2 + Q) = (sV ^ 2 - Q) + 2 * (V j * sV) := by ring
    rw [hexp]
    constructor
    · linarith
    · by_cases hcase : c ≤ sd
      · nlinarith [mul_le_mul_of_nonneg_left hcase hj0]
      · push_neg at hcase
        nlinarith [mul_nonneg (sub_nonneg.2 hjc) (sub_nonneg.2 hcase.le)]

/-- Pointwise split `X/G = min c (X/G) + max 0 (X - c G) / G`. -/
theorem meanok_split (c G X : ℚ) (hG : 0 < G) :
    X / G = min c (X / G) + max 0 (X - c * G) / G := by
  by_cases h : X / G ≤ c
  · have h' : X ≤ c * G := by rwa [div_le_iff₀ hG] at h
    rw [min_eq_right h, max_eq_left (by linarith)]
    simp
  · push_neg at h
    have h' : c * G < X := by rwa [lt_div_iff₀ hG] at h
    rw [min_eq_left h.le, max_eq_right (by linarith)]
    have hG' : G ≠ 0 := hG.ne'
    field_simp <;> ring

/-- Pointwise consequence: with `d j = min c (X j / G)`, `h j = max 0 (X j - c G)` and
`d j <= V j` on `S`,
`max c ((sum X)/G) <= c + (sum h)/G + ((sum V)^2 - sum V^2) / (2 c)`. -/
theorem meanok_pointwise {ι : Type*} [DecidableEq ι] (S : Finset ι) (X V : ι → ℚ) (c G : ℚ)
    (hc : 0 < c) (hG : 0 < G) (hX : ∀ j ∈ S, 0 ≤ X j)
    (hV : ∀ j ∈ S, min c (X j / G) ≤ V j) :
    max c ((∑ j ∈ S, X j) / G) ≤
      c + (∑ j ∈ S, max 0 (X j - c * G)) / G +
        (((∑ j ∈ S, V j) ^ 2 - ∑ j ∈ S, (V j) ^ 2) / (2 * c)) := by
  have hsum : (∑ j ∈ S, X j) / G =
      (∑ j ∈ S, min c (X j / G)) + (∑ j ∈ S, max 0 (X j - c * G)) / G := by
    rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun j _ => meanok_split c G (X j) hG)
  obtain ⟨hR0, hR2⟩ := meanok_finite S (fun j => min c (X j / G)) V c hc.le
    (fun j hj => le_min hc.le (div_nonneg (hX j hj) hG.le)) hV (fun j _ => min_le_left _ _)
  have hh : 0 ≤ (∑ j ∈ S, max 0 (X j - c * G)) / G :=
    div_nonneg (Finset.sum_nonneg (fun j _ => le_max_left _ _)) hG.le
  have hR : 0 ≤ ((∑ j ∈ S, V j) ^ 2 - ∑ j ∈ S, (V j) ^ 2) / (2 * c) :=
    div_nonneg hR0 (by linarith)
  rw [hsum]
  refine max_le (by linarith) ?_
  by_cases hcase : c ≤ ∑ j ∈ S, min c (X j / G)
  · have : (∑ j ∈ S, min c (X j / G) - c) ≤
        ((∑ j ∈ S, V j) ^ 2 - ∑ j ∈ S, (V j) ^ 2) / (2 * c) := by
      rw [le_div_iff₀ (by linarith)]
      nlinarith [hR2]
    linarith
  · push_neg at hcase
    linarith

end Short2755.Primary.RootGame.Alias29.External.Final2754P
