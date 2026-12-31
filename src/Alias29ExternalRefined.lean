import Alias29ExternalWidePay
import RootRoutePad

/- The tighter reciprocal form of KeyTail.tail and its application to the strong-mask
estimate come from MomentRefinedBundle. Reuse the original failure profiles and Laws,
without importing the parallel bundle's duplicate declarations. -/
namespace Short2755.Primary.RootGame.Alias29.External.Refined
open FitsCert Finset OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899.R97 (ind ind_of ind_of_not probEvent_eq_ev_ind ev_const)
open CellChoice.Build CellChoice.Build.KeyTail
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
set_option exponentiation.threshold 10000
section
variable {K A : Type} [Fintype A] (keys : ProbComp K) (bad : K → Finset A)
theorem tailRatio {m k d b : ℕ} (joint : Joint keys bad d k)
    (km : k ≤ m) (hd : 0 < d)
    (num : (Fintype.card A).descFactorial k * (b:ℕ) ≤ m.descFactorial k * d^k) :
    Pr[fun x => m ≤ (bad x).card | keys] * (b:ℕ) ≤ 1 := by
  let S := (univ : Finset A).powersetCard k
  have h (x : K) : ind (m ≤ (bad x).card) * (m.choose k : ℝ≥0∞) ≤
      ∑ s ∈ S, ind (s ⊆ bad x) := by
    by_cases hx : m ≤ (bad x).card
    · rw [ind_of hx,one_mul]
      calc
        _ ≤ ((bad x).card.choose k : ℝ≥0∞) := by exact_mod_cast Nat.choose_le_choose k hx
        _ = ∑ s ∈ (bad x).powersetCard k, ind (s ⊆ bad x) := by
          rw [sum_congr rfl (g:=fun _ => (1:ℝ≥0∞)) (fun s hs => ind_of (mem_powersetCard.mp hs).1)]
          simp
        _ ≤ _ := sum_le_sum_of_subset (fun s hs =>
          mem_powersetCard.mpr ⟨subset_univ _,(mem_powersetCard.mp hs).2⟩)
    · rw [ind_of_not hx,zero_mul]; exact bot_le
  have e := expectedValue_mono_of_support (mx:=keys) (fun x _ => h x)
  rw [expectedValue_mul_const,sumEv keys S (fun s x => ind (s ⊆ bad x))] at e
  have bound : (∑ s ∈ S, expectedValue keys (fun x => ind (s ⊆ bad x))) * (d:ℝ≥0∞)^k ≤
      ((Fintype.card A).choose k : ℝ≥0∞) := by
    rw [sum_mul]
    refine le_trans (b:=∑ _s ∈ S, (1:ℝ≥0∞)) (sum_le_sum ?_) (by simp [S])
    intro s hs
    have a := joint s (mem_powersetCard.mp hs).2
    rw [probEvent_eq_ev_ind] at a
    exact a
  rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.descFactorial_eq_factorial_mul_choose,
      mul_assoc,mul_assoc] at num
  have n := Nat.le_of_mul_le_mul_left num (Nat.factorial_pos k)
  have nn : ((Fintype.card A).choose k : ℝ≥0∞) * (b:ℕ) ≤ (m.choose k : ℝ≥0∞) * (d:ℝ≥0∞)^k := by
    exact_mod_cast n
  rw [probEvent_eq_ev_ind]
  have pos : 0 < m.choose k := Nat.choose_pos km
  apply (ENNReal.mul_le_mul_iff_left (show (m.choose k : ℝ≥0∞) * (d:ℝ≥0∞)^k ≠ 0 by positivity)
    (by finiteness)).mp
  rw [one_mul]
  refine le_trans ?_ nn
  rw [show ∀ a b c d : ℝ≥0∞, a*b*(c*d) = a*c*d*b by intros; ac_rfl]
  exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right e (bot_le)).trans bound) (bot_le)
end
def reciprocal (b : ℕ) : ℝ≥0∞ := ENNReal.ofReal ((1/b:ℚ):ℝ)
theorem convertRatio {p : ℝ≥0∞} {b : ℕ} (hb : 0 < b) (h : p * (b:ℕ) ≤ 1) : p ≤ reciprocal b := by
  unfold reciprocal
  rw [Rat.cast_div,Rat.cast_one,Rat.cast_natCast,ENNReal.ofReal_div_of_pos (by positivity),
    ENNReal.ofReal_one,ENNReal.ofReal_natCast]
  exact (ENNReal.le_div_iff_mul_le (Or.inl (by positivity)) (Or.inr (by finiteness))).mpr h
variable {K : Type} (keys : ProbComp K)
section
variable (a : K → Failures)
def massBound : ℚ := 1142841012847415678654178004768426375340788231271722793819633422784165926963513615/47494822614154711733237666538606352315884010459159615704532141343985486052630763800049934
theorem strongRatio (law : Laws keys a) :
    Pr[fun x => ¬strong (a x) | keys] ≤ ENNReal.ofReal (massBound:ℝ) := by
  unfold strong
  have t0 : Pr[fun x => ¬(a x).leaf.card ≤ 614407 | keys] ≤ reciprocal 38392616748860268407734417364316382778044350607805303 := by
    simp only [not_le,Nat.lt_iff_add_one_le]
    exact convertRatio (by decide +kernel) (tailRatio keys _ (m:=614408) law.h0 (by decide) (by decide) (by simp only [P,Branch,Tail,Fintype.card_prod,Fintype.card_fin]; decide +kernel))
  have t1 : Pr[fun x => ¬(a x).branch.card ≤ 82 | keys] ≤ reciprocal 2399387541375969957 := by
    simp only [not_le,Nat.lt_iff_add_one_le]
    exact convertRatio (by decide +kernel) (tailRatio keys _ (m:=83) law.h1 (by decide) (by decide) (by simp only [Branch,Tail,Fintype.card_prod,Fintype.card_fin]; decide +kernel))
  have t2 : Pr[fun x => ¬(a x).suffix.card ≤ 2 | keys] ≤ reciprocal 12364470614 := by
    simp only [not_le,Nat.lt_iff_add_one_le]
    exact convertRatio (by decide +kernel) (tailRatio keys _ (m:=3) law.h2 (by decide) (by decide) (by simp only [Tail,Fintype.card_prod,Fintype.card_fin]; decide +kernel))
  have t3 : Pr[fun x => ¬(a x).top.card ≤ 0 | keys] ≤ reciprocal 41698711 := by
    simp only [not_le,Nat.lt_iff_add_one_le]
    exact convertRatio (by decide +kernel) (tailRatio keys _ (m:=1) law.h3 (by decide) (by decide) (by simp only [Fintype.card_fin]; decide +kernel))
  refine (either keys _ _).trans ((add_le_add t0 ((either keys _ _).trans
    (add_le_add t1 ((either keys _ _).trans (add_le_add t2 t3))))).trans ?_)
  unfold reciprocal massBound
  push_cast
  repeat rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  norm_num
end
def reducedTier : ℚ := 1 + 3 * massBound
theorem blend (a : K → Failures) (law : Laws keys a) (pay : K → ℝ≥0∞)
    (x : ℚ) (hx : 0 ≤ x)
    (main : ∀ k, strong (a k) → pay k ≤ ENNReal.ofReal (x:ℝ))
    (weak : ∀ k, ¬strong (a k) → CellChoice.Build.KeyTail.usable (a k) → pay k ≤ ENNReal.ofReal ((3*x:ℚ):ℝ))
    (bad : ∀ k, ¬CellChoice.Build.KeyTail.usable (a k) → pay k ≤ 1) :
    expectedValue keys pay ≤ ENNReal.ofReal ((reducedTier*x+1/2^160:ℚ):ℝ) := by
  let w := ENNReal.ofReal ((3*x:ℚ):ℝ)
  have point (k : K) : pay k ≤ ENNReal.ofReal (x:ℝ) + ind (¬strong (a k))*w +
      ind (¬CellChoice.Build.KeyTail.usable (a k)) := by
    by_cases h : strong (a k)
    · exact (main k h).trans ((le_add_right le_rfl).trans (le_add_right le_rfl))
    by_cases u : CellChoice.Build.KeyTail.usable (a k)
    · rw [ind_of h,one_mul]
      exact (weak k h u).trans ((le_add_left le_rfl).trans (le_add_right le_rfl))
    rw [ind_of u]
    exact (bad k u).trans (le_add_left le_rfl)
  have e := expectedValue_mono_of_support (mx:=keys) (fun k _ => point k)
  rw [expectedValue_add,expectedValue_add,ev_const,expectedValue_mul_const,
    ←probEvent_eq_ev_ind,←probEvent_eq_ev_ind] at e
  refine e.trans ((add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right (strongRatio keys a law)
    (show 0 ≤ w from bot_le))) (usableMass keys a law)).trans ?_)
  have massNN : 0 ≤ massBound := by decide +kernel
  unfold eps w
  rw [← ENNReal.ofReal_mul (Rat.cast_nonneg.mpr (by positivity)),←Rat.cast_mul,
    ← ENNReal.ofReal_add (Rat.cast_nonneg.mpr hx) (Rat.cast_nonneg.mpr (by positivity)),←Rat.cast_add,
    ← ENNReal.ofReal_add (Rat.cast_nonneg.mpr (by positivity)) (Rat.cast_nonneg.mpr (by positivity)),←Rat.cast_add]
  exact le_of_eq (by unfold reducedTier; congr 2; ring)
#print axioms blend
end
end Short2755.Primary.RootGame.Alias29.External.Refined

-- rss41004
