import Uniform2754LightArrivalZero

/-! UNTESTED. Arrival checks for positive remaining counts only. `zeroOne data` replaces the entry at
`n = 0` by the constant one (the value `arrival_zero` proves for every window), so no constant coefficient
is stored or recomputed. `checkArrivalPositive` tests only `n = m + 1`; `checkArrivalPositive_eq` shows it
equals the full `checkArrivalTable` of `zeroOne data`, and `tablePass_zeroOne` gives the sparse-pass
identity from the positive check alone. No `sorry`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Paths Paired Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightCost
noncomputable section
set_option maxHeartbeats 3200000
namespace FitMenu

def zeroOne (data : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ := fun n e => if n = 0 then 1 else data n e

def checkArrivalPositive (u b q : ℕ) (w : Window) (data : ℕ → ℕ → ℕ) :=
  (List.range (q-w.k-w.x)).all fun m =>
    (List.range (m+1+1)).all fun e => data (m+1) e == arrival u b q w (m+1) e

theorem checkArrivalPositive_eq (u b q : ℕ) (w : Window) (data : ℕ → ℕ → ℕ) :
    checkArrivalTable u b q w (zeroOne data) = checkArrivalPositive u b q w data := by
  apply Bool.eq_iff_iff.mpr
  simp only [checkArrivalTable, checkArrivalPositive, List.all_eq_true, List.mem_range, beq_iff_eq]
  constructor
  · intro h m hm e he
    have := h (m+1) (by omega) e (by omega)
    simpa [zeroOne] using this
  · intro h n hn e he
    by_cases z : n = 0
    · subst z
      have : e = 0 := by omega
      subst this
      simp [zeroOne, arrival_zero]
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero z
      simpa [zeroOne] using h m (by omega) e (by omega)

theorem tablePass_zeroOne (u b q : ℕ) (p : Menu) (i j : Bool) (w : Window)
    (data : ℕ → ℕ → ℕ) (ok : checkArrivalPositive u b q w data = true) (x : ℕ) :
    tablePass u b q p i j { w with tx := x } (zeroOne data) =
      sparsePass u b q p i j { w with tx := x } :=
  tablePass_eq u b q p i j w (zeroOne data) (by rw [checkArrivalPositive_eq]; exact ok) x

#print axioms checkArrivalPositive_eq
#print axioms tablePass_zeroOne
end FitMenu
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
