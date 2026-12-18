import Uniform2754CallsRetry
import Uniform2754CallsSearch

/-! Separate retry certificate with the search fee credited on failure.
All original shared prices, masks and retry probabilities stay fixed. -/
namespace Uniform2754.Calls.Sharp
open Uniform2754.Signing
open Alt131 (ZR Z1 Z3 pL sibC)
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 4000
set_option exponentiation.threshold 500000

def allowance : ℕ := reserve + 17
def bump : ℚ := 1000050344798 / 10^12

def rest : Width → ℕ
  | .w16 => 747892 | .w32 => 750784 | .w64 => 758900

def residual : Width → ℚ
  | .w16 => 1144938133356 / 10^12 * 2^3
  | .w32 => 1154785844113 / 10^12 * 2^3
  | .w64 => 1182876881752 / 10^12 * 2^3

theorem caps (w : Width) :
    allowance = 3525 ∧ cost (search w) + 722181 = feeAt w + rest w ∧
    cost (search w) + 722181 + overhead w + 17 ≤ rows.getD 15 0 + rows.getD 8 0 := by
  cases w <;> decide +kernel

theorem bump_le : R ^ 17 ≤ (bump : ℝ) := by
  refine (pow_le_pow_left₀ (zero_le_one.trans rate_one) Alias29.Signing.rate_le 17).trans ?_
  rw [← Rat.cast_pow]
  exact Rat.cast_le.mpr (by decide +kernel)

theorem residual_le (w : Width) : R ^ rest w ≤ (residual w : ℝ) := by
  cases w
  · unfold residual rest
    push_cast
    exact Alias29.Signing.grid (n:=747892) (i:=3) (m:=1144938133356) (a:=2741) (d:=14037) (by decide) (by decide +kernel) (by decide +kernel)
  · unfold residual rest
    push_cast
    exact Alias29.Signing.grid (n:=750784) (i:=3) (m:=1154785844113) (a:=2456) (d:=11829) (by decide) (by decide +kernel) (by decide +kernel)
  · unfold residual rest
    push_cast
    exact Alias29.Signing.grid (n:=758900) (i:=3) (m:=1182876881752) (a:=3957) (d:=16331) (by decide) (by decide +kernel) (by decide +kernel)

def price (w : Width) := bump * z w.row
def loss (w : Width) := sib 0 * residual w * pL 0
def charge (w : Width) (u : ℚ) := price w * (Sr 0 * upperStages u + loss w * u)

def levels : List ℕ := [20354515017, 20438148354, 20522471719, 20607493689, 20693222984,
  20779668468, 20866839155, 20954744211, 21043392957, 21132794872, 21222959598,
  21313896941, 21405616876, 21498129552, 21591445291, 21685574599, 21780528164,
  21876316862, 21972951761, 22070444126, 22168805424, 22268047325, 22368181695,
  22469217424, 22570529840, 22550396167, 1000000]
def U (j : ℕ) : ℚ := levels.getD j 0 / (10^6 : ℚ)

def freshBill (w : Width) (u : ℚ) := acceptance * wt (Retry.widthIndex w) * charge w u
def combined (j : ℕ) (v u : ℚ) :=
  Retry.skipMass j * v + freshBill .w16 u + freshBill .w32 u + freshBill .w64 u + Retry.oldBill j u

theorem bound : (∀ j ≤ 26, 1 ≤ U j) ∧ U 26 = 1 ∧
    (∀ j < 26, ZR * combined j (U j) (U (j+1)) ≤ U j) ∧
    z 0 * ZR * U 0 < 65535868/1000 ∧ (65535868/1000 : ℚ) < 2^16 := by decide +kernel

#print axioms caps
#print axioms residual_le
#print axioms bound
end
end Uniform2754.Calls.Sharp
