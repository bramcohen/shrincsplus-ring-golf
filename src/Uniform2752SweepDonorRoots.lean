import Uniform2752LargeSweepEvent
import Uniform2752LargeSweepActive
import Uniform2752SweepSelectionSound
import Uniform2752SweepTransferSound
import Uniform2752LargeFirstTipPrice

/-!
# Donor root constructors and selection bounds for Heavy `3.1.2` (`sweepRetained`)

Constructs the three `Donor.Root X` families used in `Donor.event_price`:
1. `constRoot`: dropped (`c = 0`) or constant-1 (`N ≥ denom`) early roots (`a = 0`, `1 ≤ H`).
2. `lateRoot`: late-forest roots (`36 ≤ t < 44`) using `D`, `O`, and `Refresh.complete w t`,
   discharged by `Refresh.tip_rounded` + `SweepSelection.checkLateRoot_sound` (with `a = 1`
   on late sites where `edge x y = 0`, so `a x * edge x y = 0` contributes zero incoming load).
3. `activeRoot`: active early roots (`t < 36`, `0 < c`, `N < denom`) discharged by
   `Donor.active_acquire` + `SweepSelectionSound.checkRootSelection_active_sound`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.SweepDonorRoots
open Finset Contacts LargePort.Donor LargePort.FirstCover.Refresh
open LargePort.SweepSelection LargePort.SweepSelectionSound
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

variable {X : Type} [Fintype X] [DecidableEq X]

/-! ## 1. Constant-1 root (`c = 0` or `N ≥ denom`) -/

def constRoot (e : X → X → ℚ) (he : ∀ x y, 0 ≤ e x y) (H : ℚ) (hH : 0 ≤ H) : Root X where
  coeff U := if U = ∅ then 1 else 0
  edge := e
  a _ := 0
  H := H
  hc U := by split_ifs <;> norm_num
  hd := he
  ha _ := le_rfl
  hh := hH

theorem constRoot_select (e : X → X → ℚ) (he : ∀ x y, 0 ≤ e x y) (H : ℚ) (hH : 1 ≤ H)
    (P : X → ℚ) (J : Finset X) :
    acquire (constRoot e he H (by linarith)).coeff P J ≤
      (constRoot e he H (by linarith)).H * ∏ x ∈ J, (constRoot e he H (by linarith)).a x := by
  unfold acquire constRoot
  dsimp only
  by_cases hJ : J = ∅
  · subst hJ
    rw [Finset.prod_empty, mul_one]
    rw [sum_eq_single (∅ : Finset X)]
    · simpa using hH
    · intro U _ hU; simp [hU]
    · intro h; exact (h (mem_univ _)).elim
  · have hzero : ∀ U : Finset X, (if J ⊆ U then (if U = ∅ then (1 : ℚ) else 0) * ∏ x ∈ U, P x else 0) = 0 := by
      intro U
      split_ifs with hsub hU
      · subst hU; exact (hJ (subset_empty.mp hsub)).elim
      · simp
      · rfl
    rw [sum_eq_zero (fun U _ => hzero U)]
    have : 0 ≤ H * ∏ _x ∈ J, (0 : ℚ) := mul_nonneg (by linarith) (prod_nonneg fun _ _ => le_rfl)
    exact this

theorem constRoot_incoming (e : X → X → ℚ) (he : ∀ x y, 0 ≤ e x y) (H : ℚ) (hH : 0 ≤ H) (y : X) :
    (∑ x, (constRoot e he H hH).a x * (constRoot e he H hH).edge x y) = 0 := by
  simp [constRoot]

/-! ## 2. Late-forest root (`36 ≤ t < 44`) -/

def lateCoeff (siteD siteO : X) (tips : Finset (Finset X)) (U : Finset X) : ℚ :=
  (if U = {siteD} then 1 else 0) +
  (if U = {siteO} then 1 else 0) +
  (if U ∈ tips then 1 else 0)

theorem lateCoeff_nonneg (siteD siteO : X) (tips : Finset (Finset X)) (U : Finset X) :
    0 ≤ lateCoeff siteD siteO tips U := by
  unfold lateCoeff
  apply add_nonneg (add_nonneg _ _) _ <;> split_ifs <;> norm_num

def lateRoot (e : X → X → ℚ) (he : ∀ x y, 0 ≤ e x y)
    (siteD siteO : X) (tips : Finset (Finset X))
    (lateSite : X → Prop) (H : ℚ) (hH : 0 ≤ H) : Root X where
  coeff := lateCoeff siteD siteO tips
  edge := e
  a x := if lateSite x then 1 else 0
  H := H
  hc := lateCoeff_nonneg siteD siteO tips
  hd := he
  ha x := by split_ifs <;> norm_num
  hh := hH

theorem lateRoot_select (e : X → X → ℚ) (he : ∀ x y, 0 ≤ e x y)
    (siteD siteO : X) (tips : Finset (Finset X))
    (lateSite : X → Prop) (H : ℚ) (hH : 0 ≤ H) (P : X → ℚ) (hP : ∀ x, 0 ≤ P x)
    (hD : lateSite siteD) (hO : lateSite siteO) (hT : ∀ U ∈ tips, ∀ x ∈ U, lateSite x)
    (hsum : P siteD + P siteO + ∑ U ∈ tips, ∏ x ∈ U, P x ≤ H) (J : Finset X) :
    acquire (lateRoot e he siteD siteO tips lateSite H hH).coeff P J ≤
      (lateRoot e he siteD siteO tips lateSite H hH).H *
        ∏ x ∈ J, (lateRoot e he siteD siteO tips lateSite H hH).a x := by
  by_cases hJ : ∀ x ∈ J, lateSite x
  · have hprod : (∏ x ∈ J, (lateRoot e he siteD siteO tips lateSite H hH).a x) = 1 := by
      refine prod_eq_one fun x hx => ?_
      simp [lateRoot, hJ x hx]
    rw [hprod, mul_one]
    change acquire (lateCoeff siteD siteO tips) P J ≤ H
    have hmono : acquire (lateCoeff siteD siteO tips) P J ≤
        acquire (lateCoeff siteD siteO tips) P ∅ := by
      unfold acquire
      refine sum_le_sum fun U _ => ?_
      split_ifs
      · exact le_rfl
      · exact mul_nonneg (lateCoeff_nonneg _ _ _ _) (prod_nonneg fun _ _ => hP _)
    refine hmono.trans ?_
    have heq : acquire (lateCoeff siteD siteO tips) P ∅ =
        P siteD + P siteO + ∑ U ∈ tips, ∏ x ∈ U, P x := by
      unfold acquire lateCoeff
      simp only [empty_subset, ↓reduceIte, add_mul, sum_add_distrib]
      have h1 : (∑ U : Finset X, (if U = {siteD} then (1 : ℚ) else 0) * ∏ x ∈ U, P x) = P siteD := by
        rw [sum_eq_single ({siteD} : Finset X)]
        · simp
        · intro U _ hU; simp [hU]
        · intro h; exact (h (mem_univ _)).elim
      have h2 : (∑ U : Finset X, (if U = {siteO} then (1 : ℚ) else 0) * ∏ x ∈ U, P x) = P siteO := by
        rw [sum_eq_single ({siteO} : Finset X)]
        · simp
        · intro U _ hU; simp [hU]
        · intro h; exact (h (mem_univ _)).elim
      have h3 : (∑ U : Finset X, (if U ∈ tips then (1 : ℚ) else 0) * ∏ x ∈ U, P x) =
          ∑ U ∈ tips, ∏ x ∈ U, P x := by
        simp only [ite_mul, one_mul, zero_mul, sum_ite_mem, univ_inter]
      rw [h1, h2, h3]
    rw [heq]
    exact hsum
  · push_neg at hJ
    obtain ⟨x0, hx0J, hx0not⟩ := hJ
    have hzero : acquire (lateCoeff siteD siteO tips) P J = 0 := by
      unfold acquire
      refine sum_eq_zero fun U _ => ?_
      split_ifs with hsub
      · have hU0 : lateCoeff siteD siteO tips U = 0 := by
          unfold lateCoeff
          have h1 : U ≠ {siteD} := fun eq => hx0not (by rw [eq] at hsub; simpa using hsub hx0J ▸ hD)
          have h2 : U ≠ {siteO} := fun eq => hx0not (by rw [eq] at hsub; simpa using hsub hx0J ▸ hO)
          have h3 : U ∉ tips := fun hmem => hx0not (hT U hmem x0 (hsub hx0J))
          simp [h1, h2, h3]
        simp [hU0]
      · rfl
    change acquire (lateCoeff siteD siteO tips) P J ≤ _
    rw [hzero]
    exact mul_nonneg hH (prod_nonneg fun x _ => (lateRoot e he siteD siteO tips lateSite H hH).ha x)

theorem lateRoot_incoming (e : X → X → ℚ) (he : ∀ x y, 0 ≤ e x y)
    (siteD siteO : X) (tips : Finset (Finset X))
    (lateSite : X → Prop) (H : ℚ) (hH : 0 ≤ H) (y : X)
    (hzero : ∀ x, lateSite x → e x y = 0) :
    (∑ x, (lateRoot e he siteD siteO tips lateSite H hH).a x *
      (lateRoot e he siteD siteO tips lateSite H hH).edge x y) = 0 := by
  refine sum_eq_zero fun x _ => ?_
  unfold lateRoot
  dsimp only
  split_ifs with hx
  · rw [hzero x hx, mul_zero]
  · rw [zero_mul]

/-- Specialize `lateRoot_select` to `Refresh.complete w t` (`36 ≤ t < 43`) via `Refresh.tip_rounded`
and `SweepSelection.checkLateRoot_sound`. -/
theorem lateRoot_select_of_cert (e : X → X → ℚ) (he : ∀ x y, 0 ≤ e x y)
    (w : Path) (t : ℕ) (ht : 36 ≤ t) (ht43 : t < 43)
    (Pt Pt1 r rho88 : ℕ) (hok : checkLateRoot t Pt Pt1 r rho88 = true)
    (siteD siteO : X) (kSite : ℕ × ℕ → X) (hkInj : Function.Injective kSite)
    (lateSite : X → Prop) (P : X → ℚ) (hP : ∀ x, 0 ≤ P x)
    (hD : lateSite siteD) (hO : lateSite siteO)
    (hT : ∀ A ∈ complete w t, ∀ u ∈ A, lateSite (kSite (tipKey w t u)))
    (hPD : P siteD ≤ (Pt : ℚ) / 2048) (hPO : P siteO ≤ (Pt1 : ℚ) / 2048)
    (hPT : ∀ A ∈ complete w t, ∀ u ∈ A, P (kSite (tipKey w t u)) ≤ (r : ℚ) / 2048) :
    let tips := (complete w t).image fun A => A.image (fun u => kSite (tipKey w t u))
    let H : ℚ := (rho88 : ℚ) / 2^88
    ∀ J : Finset X,
      acquire (lateRoot e he siteD siteO tips lateSite H (by positivity)).coeff P J ≤
        (lateRoot e he siteD siteO tips lateSite H (by positivity)).H *
          ∏ x ∈ J, (lateRoot e he siteD siteO tips lateSite H (by positivity)).a x := by
  intro tips H J
  obtain ⟨hr0, hrle, hbound⟩ := checkLateRoot_sound t Pt Pt1 r rho88 hok
  have hne43 : t ≠ 43 := by omega
  simp only [hne43, ↓reduceIte] at hbound
  refine lateRoot_select e he siteD siteO tips lateSite H (by positivity) P hP hD hO ?_ ?_ J
  · intro U hU x hx
    obtain ⟨A, hA, rfl⟩ := mem_image.mp hU
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
    exact hT A hA u hu
  · have htip : ∑ U ∈ tips, ∏ x ∈ U, P x ≤
        (Uniform2752InteriorBandRates.complete (2^88) 2048 (44 - t) r : ℚ) / 2^88 := by
      have hcomp := Refresh.tip_rounded w t ht (2^88) 2048 r (by positivity) (by decide) hr0 hrle
        (fun p => P (kSite p)) (fun p => hP (kSite p)) hPT
      refine le_trans ?_ hcomp
      have heq_tips : tips = ((complete w t).image fun A => A.image (tipKey w t)).image
          (fun B => B.image kSite) := by
        ext U; simp [tips, Finset.image_image, Function.comp_def]
      rw [heq_tips]
      refine (sum_image_le_of_nonneg (fun B _ => prod_nonneg fun x _ => hP x)).trans (le_of_eq ?_)
      refine sum_congr rfl fun B _ => ?_
      exact prod_image (fun x _ y _ h => hkInj h)
    linarith

end
#print axioms constRoot_select
#print axioms lateRoot_select
#print axioms lateRoot_select_of_cert
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.SweepDonorRoots
