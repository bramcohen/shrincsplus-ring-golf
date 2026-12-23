import Uniform2754LightMatrixSupply
import Uniform2754LightTicketTail

/-! UNTESTED. One boolean test per age triple for a matrix supply: the two fold checks of the continuation
tiles and the terminal scalar against `ticketTail`. `MatrixSupply.of_test` derives `MatrixSupply.Valid`
from the test at every triple through `MatrixSupply.of_fold`, with `MatrixValid` as premise. No `sorry`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Paths Paired Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightCost
noncomputable section
set_option maxHeartbeats 2800000
namespace FitMenu

open _root_.Uniform2754.LightMatrixBank
open _root_.Uniform2754.LightKernelWords

def supplyTest (M : Bank) (p : Menu) (S : MatrixSupply) (k n e : ℕ) : Bool :=
  foldCheck (_root_.Uniform2754.LightMatrixBank.continuation M false) p k n e (S.lanes false k n e) &&
    foldCheck (_root_.Uniform2754.LightMatrixBank.continuation M true) p k n e (S.lanes true k n e) &&
    decide (S.last k n e = ticketTail M p k n e (min (k+n) 2))

theorem MatrixSupply.of_test {u b q : ℕ} {M : Bank} {p : Menu} (S : MatrixSupply)
    (matrix : MatrixValid u b q M)
    (ok : ∀ k ≤ q, ∀ n ≤ q-k, ∀ e ≤ n, supplyTest M p S k n e = true) :
    S.Valid u b q p := by
  apply MatrixSupply.of_fold S matrix
  · intro i k hk n hn e he
    have h := ok k hk n hn e he
    simp only [supplyTest, Bool.and_eq_true, decide_eq_true_eq] at h
    cases i
    · exact h.1.1
    · exact h.1.2
  · intro k hk n hn e he
    have h := ok k hk n hn e he
    simp only [supplyTest, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.2

#print axioms MatrixSupply.of_test
end FitMenu
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
