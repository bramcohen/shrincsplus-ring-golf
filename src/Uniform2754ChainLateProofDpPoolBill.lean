import Uniform2754ChainLateProofDpPoolRate

/-! The two pool estimates in the precise units of the transition sum. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.CensusDp
open Finset
variable {n j t a c : ℕ} {coarse : Bool} {h : Hist} {S T E : Finset (Fin n)}
    {rate : ℕ → ℕ → Bool → ℚ} (i mode : ℕ) {f : Output → ℚ}

theorem Fits.direct (fit : Fits j t coarse h a S E)
    (mono : ∀ u d, rate u d true ≤ rate u d false)
    (size : S.card = picks n j t h a) (age : a = 1 ∨ 9 ≤ ageAt j t) (nn : ∀ o, 0 ≤ f o) :
    let s := joined i mode
    (∑ l ∈ S, directBill (laneRate rate a E t 2049 l) (laneRate rate a E t 1024 l)
        (rebated j (base j) t h.flags && !h.pending)
        (f (out j t h s a false h.pending true 3))
        (f (out j t h s a false true true 0))
        (f (out j t h (s+1) a false h.pending true 1))) ≤
      directChoices n j t coarse rate h i mode f a := by
  rw [direct_eq _ _ _ _ _ _ _ _ _ _ age]
  have cc := fit.sum mono t 2049
  have fc := fit.sum mono t 1024
  rw [size] at cc fc
  exact direct_pool S _ _ _ cc fc (nn _) (nn _) (nn _)

theorem Fits.pair (fit : Fits j t coarse h a S E) (other : Fits j t coarse h c T E)
    (hr : ∀ u d v, 0 ≤ rate u d v) (mono : ∀ u d, rate u d true ≤ rate u d false)
    (size : S.card = picks n j t h a)
    (erased : ∀ l ∈ S, (T.erase l).card = picks n j t h c - (if a = c then 1 else 0))
    (age : c = 1 ∨ 8 ≤ ageAt j t) (room : (if a = c then 1 else 0) < picks n j t h c)
    (nn : ∀ o, 0 ≤ f o) :
    (∑ l ∈ S, ∑ q ∈ T.erase l, laneRate rate a E (t+1) 1024 l *
      laneRate rate c E (t+1) 1023 q) *
        f (out j t h (joined i mode) (a+c) true h.pending true 3) ≤
      pairChoices n j t coarse rate h i mode f a c := by
  rw [pair_eq _ _ _ _ _ _ _ _ _ _ _ age room]
  apply mul_le_mul_of_nonneg_right _ (nn _)
  have first := fit.sum mono (t+1) 1024
  rw [size] at first
  apply pair_pool S T _ _ (fun l _ => hr _ _ _)
    (mul_nonneg (Nat.cast_nonneg _) (cost_nn hr _ _ _ _ _ _ _ _ _)) first
  intro l hl
  have second := (other.sub (erase_subset l T)).sum mono (t+1) 1023
  rw [erased l hl] at second
  exact second

#print axioms Fits.direct
#print axioms Fits.pair
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.CensusDp
