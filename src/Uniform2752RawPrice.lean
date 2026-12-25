import Uniform2752JoinPrice

/-! Prices for a lazy join on independent raw words reduced modulo a
candidate modulus. Couple all coordinates at once, so the same estimate
covers a stopping index that depends on the entire pair of label lists. -/

namespace Uniform2752.JoinPrice.Raw
open Finset BigOperators ShrincsGolfCandidate.Match
open JoinTails (moduli)
set_option autoImplicit false

/-- The first coordinates supply the left list, the rest the right list. -/
abbrev Tape (K N : ℕ) := Fin N → Fin K

def split (d N : ℕ) : Tape d N ≃ Labels d N :=
  let e : Fin ((N+1)/2) ⊕ Fin (N/2) ≃ Fin N :=
    finSumFinEquiv.trans (finCongr (by omega))
  (e.symm.arrowCongr (Equiv.refl _)).trans (Equiv.sumArrowEquivProdArrow _ _ _)

variable {K N d : ℕ}

def labels (hd : 1 < d) (ω : Tape K N) : Labels d N :=
  split d N fun j => ⟨(ω j).val % d, Nat.mod_lt _ (by omega)⟩

private theorem incomplete (hk : 2^119 ≤ K) (hn : N ≤ 2^15) (hd : 1 < d)
    (hm : d ≤ 2^9) :
    300000 * pr (fun ω : Tape K N => ∃ j, ¬(ω j).val / d < K / d) ≤
      1 / (scale : ℝ) := by
  have pos : 0 < K := lt_of_lt_of_le (by positivity) hk
  have u := pr_exists univ (fun j (ω : Tape K N) => ¬(ω j).val / d < K / d)
    _ fun j _ => JoinTails.incomplete_coord pos (by omega : 0 < d) j
  simp only [mem_univ, true_and, card_univ, Fintype.card_fin] at u
  calc
    _ ≤ 300000 * ((N : ℝ) * (d * (1 / (K:ℝ)))) := by gcongr
    _ ≤ 300000 * (2^15 * (2^9 * (1 / (2:ℝ)^119))) := by gcongr <;> exact_mod_cast ‹_›
    _ ≤ _ := by norm_num [scale]

variable {i : Fin 3} {j : Fin 8}

/-- The increase in any bounded cost over the ideal independent labels
is at most one fixed-point unit. The bad event includes every draw in
the incomplete last block, even if the scan never reaches that draw. -/
theorem padded_bound (hk : 2^119 ≤ K) (hn : N ≤ 2^15) (hd : 1 < (moduli i).get j)
    (G : Labels ((moduli i).get j) N → ℕ) (bound : ∀ p, G p ≤ 300000) :
    𝔼 ω : Tape K N, (G (labels hd ω) : ℝ) ≤ (𝔼 p, (G p : ℝ)) + 1 / scale := by
  classical
  let d := (moduli i).get j
  have hm : d ≤ 2^9 := (by decide : ∀ i : Fin 3, ∀ j : Fin 8, (moduli i).get j ≤ 2^9) i j
  have pos : 0 < K := lt_of_lt_of_le (by positivity) hk
  have : Nonempty (Fin K) := ⟨⟨0, pos⟩⟩
  have : Nonempty (Fin d) := ⟨⟨0, by unfold d; omega⟩⟩
  let bad (ω : Tape K N) := ∃ j, ¬(ω j).val / d < K / d
  let e : Equiv.Perm (Tape K N × Tape d N) :=
    (JoinTails.residueDraw i j pos (univ : Finset (Fin N)) ∅).split
  let F (ω : Tape K N) : ℝ := G (labels hd ω)
  let H (r : Tape d N) : ℝ := G (split d N r)
  let I (ω : Tape K N) : ℝ := if bad ω then 1 else 0
  have same (ω : Tape K N) (z : Tape d N) (h : ¬bad ω) : F ω = H (e (ω, z)).2 := by
    have eq : (e (ω, z)).2 = fun t => ⟨(ω t).val % d, Nat.mod_lt _ (by unfold d; omega)⟩ := by
      funext t
      apply Fin.ext
      exact JoinTails.residueDraw_at i j pos univ ∅ ω z t
        (of_not_not fun ht => h ⟨t, ht⟩)
    unfold H
    rw [eq]
    rfl
  have ideal : 𝔼 p, H (e p).2 = 𝔼 p, (G p : ℝ) :=
    (ex_equiv e (fun p => H p.2)).trans ((ex_snd (Ω := Tape K N) H).trans
      (ex_equiv (split d N) (fun p => (G p : ℝ))))
  have hi : pr bad = 𝔼 ω, I ω := by
    unfold pr
    exact expect_congr rfl fun _ _ => by unfold I; congr
  change 𝔼 ω, F ω ≤ _
  refine le_trans ?_ (add_le_add le_rfl (incomplete hk hn hd hm))
  rw [← ex_fst (Ω' := Tape d N) F, ← ideal, hi, ← ex_fst (Ω' := Tape d N) I,
    mul_expect, ← expect_add_distrib]
  apply ex_le_ex
  rintro ⟨ω,z⟩
  by_cases h : bad ω
  · simp only [I, if_pos h, mul_one]
    apply le_add_of_nonneg_of_le (Nat.cast_nonneg _)
    unfold F
    exact_mod_cast bound (labels hd ω)
  · simp only [I, if_neg h, mul_zero, add_zero, same ω z h, le_refl]

/-- Pay the extra unit only for positive demand. -/
def price (d N : ℕ) (W : ℕ → ℕ) (t : ℕ) :=
  rounded N W (score d W t N + min t 1)

theorem price_mono (hd : 1 < d) (N : ℕ) (W : ℕ → ℕ) : Monotone (price d N W) :=
  fun _ _ h => rounded_mono N W (Nat.add_le_add (score_mono hd N W h) (min_le_min_right 1 h))

theorem moment {z : ℝ} (hk : 2^119 ≤ K) (hn : N ≤ 2^15) (hd : 1 < (moduli i).get j)
    (hz : 1 ≤ z) (hu : z ≤ 1 + 1 / 300000)
    {W : ℕ → ℕ} (hW : Monotone W) (hM : W N - W 0 < 300000) (t : ℕ) :
    𝔼 ω : Tape K N, z ^ W (Pair.used N t (labels hd ω)) ≤
      z ^ price ((moduli i).get j) N W t := by
  have : Nonempty (Fin K) := ⟨⟨0, lt_of_lt_of_le (by positivity) hk⟩⟩
  have le (p : Labels ((moduli i).get j) N) : Pair.used N t p ≤ N :=
    (card_filter_le _ _).trans (by simp)
  unfold price
  refine moment_of_mean hz hu hW hM (fun ω => le (labels hd ω)) ?_
  by_cases ht : t = 0
  · subst t
    simp only [Pair.used, Nat.not_lt_zero, filter_false, card_empty, Nat.sub_self,
      Nat.cast_zero, expect_const_zero]
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  rw [min_eq_right (by omega : 1 ≤ t), Nat.cast_add, Nat.cast_one, add_div]
  refine (padded_bound hk hn hd (fun p => W (Pair.used N t p) - W 0)
    (fun p => (Nat.sub_le_sub_right (hW (le p)) _).trans hM.le)).trans ?_
  exact add_le_add (JoinPrice.mean hd N t hW) le_rfl

/-- Price the prefixes requested by the raw parent draw. The product
requires an independent parent tape and two independent child tapes. -/
theorem compose {z : ℝ} {L R : Type} [Fintype L] [Fintype R]
    (hk : 2^119 ≤ K) (hn : N ≤ 2^15) (hd : 1 < (moduli i).get j)
    (hz : 1 ≤ z) (hu : z ≤ 1 + 1 / 300000)
    {left : ℕ → L → ℕ} {right : ℕ → R → ℕ} {A B : ℕ → ℕ}
    (hA : Monotone A) (hB : Monotone B)
    (hl : Fits z left ((N+1)/2) A) (hr : Fits z right (N/2) B)
    (hM : bill A B N - bill A B 0 < 300000) (t : ℕ) :
    𝔼 p : Tape K N × L × R, z ^ calls left right t (labels hd p.1, p.2) ≤
      z ^ price ((moduli i).get j) N (bill A B) t :=
  (separate_map (labels hd) hz hl hr t).trans
    (moment hk hn hd hz hu (bill_mono hA hB) hM t)

#print axioms padded_bound
#print axioms price_mono
#print axioms moment
#print axioms compose

end Uniform2752.JoinPrice.Raw
