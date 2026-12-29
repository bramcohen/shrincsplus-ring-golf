import Uniform2752LargePort

/-!
# Changing the (3,5] exit interval at one width and load

Use the directed endpoints in docs/reduction/Uniform2754WorkerThreeDeepFull.md §2.
The integer savings apply to the computed prices, with one copy of each
saving in the masked sum. The middle spill is priced separately.
-/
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

end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort
