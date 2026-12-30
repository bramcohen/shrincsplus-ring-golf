import HeavyExitTotal2752
import Uniform2752InteriorBandFreshBasic
import Uniform2752LargeSweepFresh

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

variable {X : Type} [Fintype X] [DecidableEq X]

namespace Ledger
open _root_.Short2755.Primary.RootGame.Alias29.Contacts
open _root_.Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Direct
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook.WordTariff.Histories.MarkerTerms.NearArc
open Uniform2752InteriorBandRates
variable (I : Uniform2752InteriorBandRates.Inputs) (s : ℕ) (z : Bool)

def exitCap : ℚ := ((extra I s z : ℚ) + nearCap I.triple z (s-I.j)) / 2048

def nonhead (D : ℕ) := (value (basic I.u I.q s) - D) / 2048 + exitCap I s z

theorem base_eq (hu : 2 ≤ I.u) (live : 1024 < I.u * 2^s) :
    value (basic I.u I.q s) / 2048 =
      max ((I.q : ℚ)/2048) (I.q * freshRate I.u s) := by
  rw [Labels.Fresh.basic_max hu live,div_eq_mul_inv,max_mul_of_nonneg _ _ (by norm_num)]
  refine congrArg₂ max (div_eq_mul_inv _ _).symm ?_
  unfold freshRate Labels.Fresh.hits ceiling
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  ring

theorem base_nn (hu : 2 ≤ I.u) (live : 1024 < I.u * 2^s) {D : ℕ} (hd : D ≤ I.q) :
    0 ≤ nonhead I s z D := by
  have le : (D : ℚ) ≤ I.q := by exact_mod_cast hd
  have h := le_max_left ((I.q : ℚ)/2048) (I.q * freshRate I.u s)
  rw [← base_eq I s hu live] at h
  exact add_nonneg (by linarith) (div_nonneg (add_nonneg (Nat.cast_nonneg _) (cap_nn _ _ _))
    (by norm_num))

theorem budget (hu : 2 ≤ I.u) (live : 1024 < I.u * 2^s) (D : ℕ) :
    max ((I.q : ℚ)/2048) (I.q * freshRate I.u s) + exitCap I s z =
      nonhead I s z D + D / (2048:ℚ) := by
  rw [← base_eq I s hu live,nonhead]
  ring
end Ledger

#print axioms Ledger.base_eq
#print axioms Ledger.base_nn
#print axioms Ledger.budget
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
