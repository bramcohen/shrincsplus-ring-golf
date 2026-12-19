import Uniform2754HighSourceOrderedEventNormRecR
/-!
Marginals of the cover process (amine).  Built and axiom-checked (standard axioms only).  No `sorry`.  Additive.

The cover process on sets of sites: state `Y` (open nodes at date `t`), `Z = Y ∪ roots t`, `K = kids Z`, the next state is `K \ A` with `A` distributed by `piw(A) = w^|A| F'^(|K|-|A|) / kappa^|K|` (each child closed with probability `w/kappa`, open with probability `p = F'/kappa`, independently).
* `piw_sum` : `sum over A of piw(A) = 1`.
* `piw_mem` : `sum over A of piw(A) * [c in K \ A] = p * [c in K]` (the marginal of the product measure).
* `ExY k t Y h` : the expectation of `h` at the state `k` steps later.
* `marg_le` : `ExY k t Y [c in .] <= sum over x of gam k t x c * [x in Y] + del k t c`, with the explicit nonnegative coefficients `gam`, `del` (`Tm y x` = the number of `b` with `step x b = y`): the first moment of the open set is bounded by a linear recursion, to be solved by the vertex counts.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset
open scoped Classical
noncomputable section

/-- The closing weight of a child set. -/
def piw (w Fp κ : ℚ) (K A : Finset Site) : ℚ := w ^ A.card * Fp ^ (K.card - A.card) / κ ^ K.card

theorem piw_nonneg (w Fp : ℚ) (hw : 0 ≤ w) (hF : 0 ≤ Fp) (hκ : 0 ≤ w + Fp) (K A : Finset Site) :
    0 ≤ piw w Fp (w + Fp) K A := by
  unfold piw
  exact div_nonneg (mul_nonneg (pow_nonneg hw _) (pow_nonneg hF _)) (pow_nonneg hκ _)

theorem piw_sum (w Fp : ℚ) (K : Finset Site) (hκ : w + Fp ≠ 0) :
    ∑ A ∈ K.powerset, piw w Fp (w + Fp) K A = 1 := by
  unfold piw
  rw [← Finset.sum_div, Finset.sum_pow_mul_eq_add_pow]
  exact div_self (pow_ne_zero _ hκ)

theorem piw_mem (w Fp : ℚ) (K : Finset Site) (c : Site) (hκ : w + Fp ≠ 0) :
    ∑ A ∈ K.powerset, piw w Fp (w + Fp) K A * (if c ∈ K \ A then 1 else 0) =
      if c ∈ K then Fp / (w + Fp) else 0 := by
  by_cases hc : c ∈ K
  · rw [if_pos hc]
    have e1 : ∀ A ∈ K.powerset, piw w Fp (w + Fp) K A * (if c ∈ K \ A then (1 : ℚ) else 0) =
        if c ∉ A then piw w Fp (w + Fp) K A else 0 := by
      intro A _
      by_cases hcA : c ∈ A
      · simp [hcA]
      · simp [hcA, hc]
    rw [Finset.sum_congr rfl e1, ← Finset.sum_filter]
    have hfil : K.powerset.filter (fun A => c ∉ A) = (K.erase c).powerset := by
      ext A
      simp only [Finset.mem_filter, Finset.mem_powerset]
      constructor
      · rintro ⟨h1, h2⟩ x hx
        exact Finset.mem_erase.mpr ⟨fun e => h2 (e ▸ hx), h1 hx⟩
      · intro h
        refine ⟨fun x hx => Finset.mem_of_mem_erase (h hx), fun hcA => ?_⟩
        have := h hcA
        simp at this
    rw [hfil]
    have hK : K.card = (K.erase c).card + 1 := by
      have := Finset.card_erase_add_one hc
      omega
    have e2 : ∀ A ∈ (K.erase c).powerset, piw w Fp (w + Fp) K A =
        Fp * (w ^ A.card * Fp ^ ((K.erase c).card - A.card)) / (w + Fp) ^ ((K.erase c).card + 1) := by
      intro A hA
      have hs := Finset.card_le_card (Finset.mem_powerset.mp hA)
      unfold piw
      rw [hK]
      have : (K.erase c).card + 1 - A.card = ((K.erase c).card - A.card) + 1 := by omega
      rw [this, pow_succ]
      ring
    rw [Finset.sum_congr rfl e2, ← Finset.sum_div, ← Finset.mul_sum,
      Finset.sum_pow_mul_eq_add_pow, pow_succ]
    field_simp
  · rw [if_neg hc]
    refine Finset.sum_eq_zero fun A _ => ?_
    have : c ∉ K \ A := fun h => hc (Finset.mem_sdiff.mp h).1
    simp [this]

/-- The probability that a child is open. -/
def pp (q : ℚ) (r F : ℕ → ℚ) (t : ℕ) : ℚ := F (t + 1) / (q * r t + F (t + 1))

/-- The number of `b` with `step x b = y`. -/
def Tm (y x : Site) : ℚ := (if step x false = y then 1 else 0) + (if step x true = y then 1 else 0)

theorem Tm_nonneg (y x : Site) : 0 ≤ Tm y x := by
  unfold Tm
  have h1 : (0 : ℚ) ≤ (if step x false = y then 1 else 0) := by split_ifs <;> norm_num
  have h2 : (0 : ℚ) ≤ (if step x true = y then 1 else 0) := by split_ifs <;> norm_num
  linarith

theorem ind_kids_le (Z : Finset Site) (c : Site) :
    (if c ∈ kids Z then (1 : ℚ) else 0) ≤ ∑ x, Tm c x * (if x ∈ Z then 1 else 0) := by
  by_cases hc : c ∈ kids Z
  · rw [if_pos hc]
    obtain ⟨x, hx, b, hb⟩ := (mem_kids Z c).mp hc
    have hT : (1 : ℚ) ≤ Tm c x := by
      have h1 : (0 : ℚ) ≤ (if step x false = c then 1 else 0) := by split_ifs <;> norm_num
      have h2 : (0 : ℚ) ≤ (if step x true = c then 1 else 0) := by split_ifs <;> norm_num
      unfold Tm
      rcases b with _ | _
      · have h3 : (if step x false = c then (1 : ℚ) else 0) = 1 := if_pos hb
        linarith
      · have h3 : (if step x true = c then (1 : ℚ) else 0) = 1 := if_pos hb
        linarith
    have hterm : Tm c x * (if x ∈ Z then (1 : ℚ) else 0) ≥ 1 := by
      rw [if_pos hx, mul_one]
      exact hT
    refine le_trans hterm (Finset.single_le_sum (f := fun x => Tm c x * (if x ∈ Z then (1 : ℚ) else 0))
      (fun x _ => ?_) (Finset.mem_univ x))
    exact mul_nonneg (Tm_nonneg c x) (by split_ifs <;> norm_num)
  · rw [if_neg hc]
    exact Finset.sum_nonneg fun x _ => mul_nonneg (Tm_nonneg c x) (by split_ifs <;> norm_num)

/-- The expectation of an observable `k` steps later. -/
def ExY (q : ℚ) (r F : ℕ → ℚ) (roots : ℕ → Finset Site) :
    ℕ → ℕ → Finset Site → (Finset Site → ℚ) → ℚ
  | 0, _, Y, h => h Y
  | k + 1, t, Y, h => ∑ A ∈ (kids (Y ∪ roots t)).powerset,
      piw (q * r t) (F (t + 1)) (q * r t + F (t + 1)) (kids (Y ∪ roots t)) A *
        ExY q r F roots k (t + 1) (kids (Y ∪ roots t) \ A) h

/-- The linear coefficients of the marginal bound. -/
def gam (q : ℚ) (r F : ℕ → ℚ) : ℕ → ℕ → Site → Site → ℚ
  | 0, _, x, c => if x = c then 1 else 0
  | k + 1, t, x, c => ∑ y, pp q r F t * Tm y x * gam q r F k (t + 1) y c

/-- The constant part (the roots entering later). -/
def del (q : ℚ) (r F : ℕ → ℚ) (roots : ℕ → Finset Site) : ℕ → ℕ → Site → ℚ
  | 0, _, _ => 0
  | k + 1, t, c => del q r F roots k (t + 1) c +
      ∑ y, pp q r F t * gam q r F k (t + 1) y c * ∑ x ∈ roots t, Tm y x

theorem gam_nonneg (q : ℚ) (r F : ℕ → ℚ) (hpp : ∀ t, 0 ≤ pp q r F t) :
    ∀ k t x c, 0 ≤ gam q r F k t x c := by
  intro k
  induction k with
  | zero => intro t x c; unfold gam; split_ifs <;> norm_num
  | succ k ih =>
    intro t x c
    unfold gam
    exact Finset.sum_nonneg fun y _ => mul_nonneg (mul_nonneg (hpp t) (Tm_nonneg y x)) (ih _ _ _)

theorem marg_le (q : ℚ) (r F : ℕ → ℚ) (roots : ℕ → Finset Site)
    (hw : ∀ t, 0 ≤ q * r t) (hF : ∀ t, 0 ≤ F t) (hκ : ∀ t, q * r t + F (t + 1) ≠ 0) :
    ∀ k t (Y : Finset Site) (c : Site),
      ExY q r F roots k t Y (fun Y' => if c ∈ Y' then 1 else 0) ≤
        ∑ x, gam q r F k t x c * (if x ∈ Y then 1 else 0) + del q r F roots k t c := by
  have hκ0 : ∀ t, 0 ≤ q * r t + F (t + 1) := fun t => add_nonneg (hw t) (hF _)
  have hpp : ∀ t, 0 ≤ pp q r F t := fun t => div_nonneg (hF _) (hκ0 t)
  intro k
  induction k with
  | zero =>
    intro t Y c
    show (if c ∈ Y then (1 : ℚ) else 0) ≤ _
    have : ∑ x, gam q r F 0 t x c * (if x ∈ Y then (1 : ℚ) else 0) = if c ∈ Y then 1 else 0 := by
      simp [gam]
    rw [this]
    simp [del]
  | succ k ih =>
    intro t Y c
    set Z := Y ∪ roots t with hZ
    set K := kids Z with hK
    set w := q * r t with hw'
    set Fp := F (t + 1) with hFp
    have hA : ∀ A ∈ K.powerset, piw w Fp (w + Fp) K A * ExY q r F roots k (t + 1) (K \ A)
          (fun Y' => if c ∈ Y' then 1 else 0) ≤
        piw w Fp (w + Fp) K A * (∑ y, gam q r F k (t + 1) y c * (if y ∈ K \ A then 1 else 0) +
          del q r F roots k (t + 1) c) := fun A _ =>
      mul_le_mul_of_nonneg_left (by simpa using ih (t + 1) (K \ A) c)
        (piw_nonneg w Fp (hw t) (hF _) (hκ0 t) K A)
    have e3 : ∀ A : Finset Site, piw w Fp (w + Fp) K A *
        (∑ y, gam q r F k (t + 1) y c * (if y ∈ K \ A then (1 : ℚ) else 0) +
          del q r F roots k (t + 1) c) =
        ∑ y, gam q r F k (t + 1) y c * (piw w Fp (w + Fp) K A * (if y ∈ K \ A then 1 else 0)) +
          del q r F roots k (t + 1) c * piw w Fp (w + Fp) K A := by
      intro A
      rw [mul_add, Finset.mul_sum]
      refine congrArg₂ (· + ·) ?_ ?_
      · exact Finset.sum_congr rfl fun y _ => by ring
      · ring
    have step1 : ExY q r F roots (k + 1) t Y (fun Y' => if c ∈ Y' then 1 else 0) ≤
        ∑ y, gam q r F k (t + 1) y c * (if y ∈ K then Fp / (w + Fp) else 0) +
          del q r F roots k (t + 1) c := by
      calc ExY q r F roots (k + 1) t Y (fun Y' => if c ∈ Y' then 1 else 0)
          ≤ ∑ A ∈ K.powerset, piw w Fp (w + Fp) K A * (∑ y, gam q r F k (t + 1) y c *
              (if y ∈ K \ A then 1 else 0) + del q r F roots k (t + 1) c) :=
            Finset.sum_le_sum hA
        _ = ∑ y, gam q r F k (t + 1) y c * (if y ∈ K then Fp / (w + Fp) else 0) +
              del q r F roots k (t + 1) c := by
            rw [Finset.sum_congr rfl (fun A _ => e3 A), Finset.sum_add_distrib, Finset.sum_comm]
            refine congrArg₂ (· + ·) ?_ ?_
            · refine Finset.sum_congr rfl fun y _ => ?_
              rw [← Finset.mul_sum, piw_mem w Fp K y (hκ t)]
            · rw [← Finset.mul_sum, piw_sum w Fp K (hκ t), mul_one]
    refine le_trans step1 ?_
    have hy : ∀ y, gam q r F k (t + 1) y c * (if y ∈ K then Fp / (w + Fp) else 0) ≤
        pp q r F t * gam q r F k (t + 1) y c * (∑ x, Tm y x * (if x ∈ Y then 1 else 0) +
          ∑ x ∈ roots t, Tm y x) := by
      intro y
      have hg := gam_nonneg q r F hpp k (t + 1) y c
      have h1 := ind_kids_le Z y
      have h2 : ∑ x, Tm y x * (if x ∈ Z then (1 : ℚ) else 0) ≤
          ∑ x, Tm y x * (if x ∈ Y then 1 else 0) + ∑ x ∈ roots t, Tm y x := by
        have : ∀ x : Site, Tm y x * (if x ∈ Z then (1 : ℚ) else 0) ≤
            Tm y x * (if x ∈ Y then 1 else 0) + (if x ∈ roots t then Tm y x else 0) := by
          intro x
          by_cases hxY : x ∈ Y
          · have hr : (0 : ℚ) ≤ (if x ∈ roots t then Tm y x else 0) := by
              split_ifs
              · exact Tm_nonneg y x
              · exact le_rfl
            have : x ∈ Z := Finset.mem_union_left _ hxY
            simp only [if_pos hxY, if_pos this]
            linarith
          · by_cases hxR : x ∈ roots t
            · by_cases hxZ : x ∈ Z
              · simp [hxY, hxR, hxZ]
              · exact absurd (Finset.mem_union_right _ hxR) hxZ
            · have : x ∉ Z := fun h => by
                rcases Finset.mem_union.mp h with h | h
                · exact hxY h
                · exact hxR h
              simp [hxY, hxR, this]
        calc ∑ x, Tm y x * (if x ∈ Z then (1 : ℚ) else 0)
            ≤ ∑ x, (Tm y x * (if x ∈ Y then 1 else 0) + (if x ∈ roots t then Tm y x else 0)) :=
              Finset.sum_le_sum fun x _ => this x
          _ = _ := by
              rw [Finset.sum_add_distrib]
              refine congrArg₂ (· + ·) rfl ?_
              rw [Finset.sum_ite_mem, Finset.univ_inter]
      have h3 : (if y ∈ K then (1 : ℚ) else 0) ≤ ∑ x, Tm y x * (if x ∈ Y then 1 else 0) +
          ∑ x ∈ roots t, Tm y x := le_trans h1 h2
      have hpp' : Fp / (w + Fp) = pp q r F t := rfl
      have e4 : gam q r F k (t + 1) y c * (if y ∈ K then Fp / (w + Fp) else 0) =
          pp q r F t * gam q r F k (t + 1) y c * (if y ∈ K then 1 else 0) := by
        split_ifs <;> simp [hpp'] <;> ring
      rw [e4]
      exact mul_le_mul_of_nonneg_left h3 (mul_nonneg (hpp t) hg)
    calc ∑ y, gam q r F k (t + 1) y c * (if y ∈ K then Fp / (w + Fp) else 0) +
          del q r F roots k (t + 1) c
        ≤ ∑ y, pp q r F t * gam q r F k (t + 1) y c * (∑ x, Tm y x * (if x ∈ Y then 1 else 0) +
          ∑ x ∈ roots t, Tm y x) + del q r F roots k (t + 1) c :=
          add_le_add (Finset.sum_le_sum fun y _ => hy y) le_rfl
      _ = ∑ x, gam q r F (k + 1) t x c * (if x ∈ Y then 1 else 0) +
            del q r F roots (k + 1) t c := by
          simp only [gam.eq_2, del.eq_2]
          have e5 : ∀ y : Site, pp q r F t * gam q r F k (t + 1) y c *
              (∑ x, Tm y x * (if x ∈ Y then (1 : ℚ) else 0) + ∑ x ∈ roots t, Tm y x) =
              ∑ x, pp q r F t * Tm y x * gam q r F k (t + 1) y c * (if x ∈ Y then 1 else 0) +
                pp q r F t * gam q r F k (t + 1) y c * ∑ x ∈ roots t, Tm y x := by
            intro y
            rw [mul_add, Finset.mul_sum]
            refine congrArg₂ (· + ·) ?_ rfl
            exact Finset.sum_congr rfl fun x _ => by ring
          rw [Finset.sum_congr rfl (fun y _ => e5 y), Finset.sum_add_distrib, Finset.sum_comm]
          have e6 : ∀ x : Site, ∑ y, pp q r F t * Tm y x * gam q r F k (t + 1) y c *
              (if x ∈ Y then (1 : ℚ) else 0) =
              (∑ y, pp q r F t * Tm y x * gam q r F k (t + 1) y c) * (if x ∈ Y then 1 else 0) := by
            intro x
            rw [Finset.sum_mul]
          rw [Finset.sum_congr rfl (fun x _ => e6 x)]
          ring

#print axioms marg_le
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
