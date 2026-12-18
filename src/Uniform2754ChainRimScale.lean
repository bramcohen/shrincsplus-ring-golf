import Uniform2754ChainRimDominates
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim.PackedRow
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open Pool Pool.BatchData Assignment Bands Bands.Cohorts
open Wide.History2754.Draws Signed
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000


open Polynomial





namespace MenuDP
def precision : ℕ := 2^32
def tol : ℚ := 1+512/(precision:ℚ)
def roundUp (m p d : ℕ) := (precision^m * p+d-1)/d

theorem upper (m p d : ℕ) (hd : 0 < d) :
    (p:ℚ)/d ≤ (roundUp m p d:ℚ)/(precision:ℚ)^m := by
  rw [div_le_div_iff₀ (by positivity) (pow_pos (by unfold precision; positivity) _)]
  norm_cast
  rw [Nat.mul_comm p,roundUp]
  have := Nat.mod_lt (precision^m*p+d-1) hd
  have := Nat.mod_add_div (precision^m*p+d-1) d
  rw [Nat.mul_comm _ d]
  omega

theorem capRound (m p d : ℕ) (hd : 0 < d) :
    (roundUp m p d:ℚ)/(precision:ℚ)^m ≤ (p:ℚ)/d + 1/(precision:ℚ)^m := by
  rw [←sub_le_iff_le_add,div_sub_div_same,
      div_le_div_iff₀ (pow_pos (by unfold precision; positivity) _) (by positivity),sub_mul,one_mul,
      sub_le_iff_le_add]
  norm_cast
  rw [roundUp,Nat.mul_comm p]
  have h := Nat.div_mul_le_self (precision^m*p+d-1) d
  omega

theorem tollPos : 1 ≤ tol := by unfold tol; exact le_add_of_nonneg_right (by positivity)

theorem drawRound (p d : ℕ) (hp : 0 < p) (hd : 0 < d) (lim : d ≤ 512) :
    (roundUp 1 p d:ℚ)/(precision:ℚ)^1 ≤ ((p:ℚ)/d)*tol := by
  refine (capRound 1 p d hd).trans ?_
  have pos : (0:ℚ) < precision := by unfold precision; positivity
  have low : (d:ℚ) ≤ 512*p := by
    have : d ≤ 512*p := by omega
    exact_mod_cast this
  unfold tol
  field_simp
  nlinarith

theorem splitRound (m : ℕ) (hm : m ≤ 28) :
    (roundUp m 1 m.factorial:ℚ)/(precision:ℚ)^m ≤ (1/(m.factorial:ℚ))*tol^m := by
  have : ∀ j : Fin 29,
      (roundUp j 1 j.val.factorial:ℚ)/(precision:ℚ)^j.val ≤
        (1/(j.val.factorial:ℚ))*tol^j.val := by decide +kernel
  exact this ⟨m,by omega⟩

theorem loss : tol^56 < 10000067 / 10000000 := by decide +kernel

