import Uniform2752LargePort
import Mathlib.Algebra.BigOperators.Ring.Finset

set_option autoImplicit false

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort
open Finset
open scoped Classical
noncomputable section


def credit (gain : ℚ) (k : Fin 3) (q : ℕ) : ℚ :=
  if k = 1 ∧ q = 29 then gain else 0

private theorem credit_sum (g : ℚ) : below (credit g) = g := by
  unfold below
  rw [sum_eq_single (1 : Fin 3)]
  · rw [sum_eq_single 28]
    · have h : live 1 28 := by unfold live edgeCut; decide
      simp [h, credit]
    · intro i _ hi
      have hs : i + 1 ≠ 29 := by omega
      simp [credit, hs]
    · simp
  · intro k _ hk
    simp [credit, hk]
  · simp

/-- Subtract the integer saving only from the price at width 32 and load 29. -/
def revised (t : Fin 3 → ℕ → ℕ) (g : ℚ) (k : Fin 3) (q : ℕ) : ℚ :=
  t k q - credit g k q

theorem revised_sum (t : Fin 3 → ℕ → ℕ) (g : ℚ) :
    below (revised t g) = below (fun k q => (t k q : ℚ)) - g := by
  have h := below_add (revised t g) (credit g)
  rw [credit_sum] at h
  apply eq_sub_iff_add_eq.mpr
  simpa only [revised, sub_add_cancel] using h.symm

/-- Bounds at (width 32, load 29) in weighted ticks. The unchanged part
is v, x is the old bracket, y and z are the replacements. The final
condition permits rounding the entire new product up to an integer. -/
structure ExitChange (old new : Row) (lo hi₁ hi₂ : ℚ) : Prop where
  other : ∀ k i, i ∈ range 98 → live k i → i+1 < 46 →
    ¬ (k = 1 ∧ i+1 = 29) → new k (i+1) ≤ old k (i+1)
  charges : ∃ (v x y z : ℚ) (t : ℤ), old 1 29 = t ∧ v + x ≤ t ∧
    lo ≤ x ∧ y ≤ hi₁ ∧ z ≤ hi₂ ∧ ∀ r : ℤ, v + (y+z) ≤ r → new 1 29 ≤ r

theorem replaceSum {old new : Row} {lo hi₁ hi₂ : ℚ} (g : ℤ)
    (br : ExitChange old new lo hi₁ hi₂)
    (gain : (g : ℚ) ≤ lo - (hi₁+hi₂)) : below new + g ≤ below old := by
  rw [← credit_sum (g : ℚ), ← below_add]
  refine below_mono fun k i hi hl hq => ?_
  unfold credit
  split_ifs with e
  · obtain ⟨v,x,y,z,t,ht,hx,l,u,w,hn⟩ := br.charges
    rw [e.1, e.2, ht]
    have h := hn (t - g) (by
      rw [Int.cast_sub]
      exact split_price hx l (add_le_add u w) gain)
    rw [Int.cast_sub] at h
    exact le_sub_iff_add_le.mp h
  · rw [add_zero]
    exact br.other k i hi hl hq e

theorem firstCap {old new : Row} (total : below old ≤ 390492639)
    (br : ExitChange old new (4852425043877/10^6) (2676529055882/10^6) (657643661256/10^6)) :
    below new ≤ 388974387 := by
  have h := (replaceSum 1518252 br (by norm_num)).trans total
  exact (le_sub_iff_add_le.mpr h).trans (by norm_num)

theorem middleCap {old new : Row} (total : below old ≤ 9286386)
    (br : ExitChange old new (106434115835/10^6) (62654442015/10^6) (14320388608/10^6)) :
    below new ≤ 9256927 := by
  have h := (replaceSum 29459 br (by norm_num)).trans total
  exact (le_sub_iff_add_le.mpr h).trans (by norm_num)

def firstOriginal (k : Fin 3) (q : ℕ) : ℕ :=
  let prices : List ℕ :=
    if k = 0 then [71332751, 46070240, 34115674, 21874593, 12704454, 8170520, 5349958, 3463406, 2281939, 1557300, 1173936, 940076, 826999, 890656, 517565, 262264, 143241]
    else if k = 1 then [48351916, 34802453, 25667309, 19023690, 12331154, 8825387, 6439088, 4638071, 3410501, 2590070, 2171587, 1927260, 1899545, 2320605, 1433958, 805113, 489313]
    else [460930, 331583, 246627, 178091, 116115, 83433, 61575, 44592, 33284, 25299, 21469, 18950, 18776, 23013, 13596, 7821, 4893]
  if q < 29 then 0 else prices.getD (q-29) 0

def middleOriginal (k : Fin 3) (q : ℕ) : ℕ :=
  let prices : List ℕ :=
    if k = 0 then [2380069, 1385769, 852558, 464526, 230906, 118692, 61549, 30405, 14242, 6610, 3167, 1496, 740, 373, 172, 93, 46]
    else if k = 1 then [1397158, 902078, 589486, 363553, 199275, 113308, 64827, 35278, 18194, 9307, 4924, 2569, 1400, 772, 391, 233, 127]
    else [12063, 7810, 5151, 3129, 1727, 986, 569, 312, 163, 84, 45, 24, 13, 8, 4, 3, 2]
  if q < 29 then 0 else prices.getD (q-29) 0

private theorem original_eq (t : Fin 3 → ℕ → ℕ) :
    below (fun k q => (t k q : ℚ)) = (↑(∑ k : Fin 3, ∑ i ∈ Ico 28 45, t k (i+1)) : ℚ) := by
  rw [below_eq]
  simp only [Nat.cast_sum]

theorem firstOriginal_sum : below (fun k q => (firstOriginal k q : ℚ)) ≤ 390492639 := by
  have h : ∑ k : Fin 3, ∑ i ∈ Ico 28 45, firstOriginal k (i+1) = 390492639 := by decide +kernel
  rw [original_eq, h, Nat.cast_ofNat]

theorem middleOriginal_sum : below (fun k q => (middleOriginal k q : ℚ)) ≤ 9286386 := by
  have h : ∑ k : Fin 3, ∑ i ∈ Ico 28 45, middleOriginal k (i+1) = 9286386 := by decide +kernel
  rw [original_eq, h, Nat.cast_ofNat]

end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort
