import Uniform2754ChainGuardRaise
namespace Uniform2754.ChainGuard
open Finset Short2755.Primary.RootGame.Alias29
open Reentry ChainBins Paired.ChainHistory Saturate
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 17000

def U : ℕ := 2^244
def d : ℚ := 111/100

def ceilDiv (a b : ℕ) := (a+b-1)/b

theorem ceilOK (a b : ℕ) (h : 0 < b) : a ≤ ceilDiv a b * b := by
  have e := Nat.div_add_mod (a+b-1) b
  have f := Nat.mod_lt (a+b-1) h
  unfold ceilDiv
  rw [Nat.mul_comm]
  omega

def term (k n j : ℕ) :=
  ceilDiv (numerator k (n-j) 0 j false * U * 100^j) (denom * 2048^n * 111^j)

def raw (k n : ℕ) : ℕ := (range (n+1)).sup (term k n)
def scalar (k n : ℕ) : ℚ := (raw k n:ℚ)/U

theorem termIneq (k n j z : ℕ) (hj : j ≤ n) (hz : term k n j ≤ z) :
    value k (n-j) 0 j false ≤ (z:ℚ)/U * d^j := by
  have h : 0 < denom := by decide
  have u : 0 < U := by decide
  have a := (ceilOK _ _ (show 0 < denom * 2048^n * 111^j by positivity)).trans
    (Nat.mul_le_mul_right _ (show ceilDiv (numerator k (n-j) 0 j false * U * 100^j) _ ≤ z from hz))
  have c : (numerator k (n-j) 0 j false:ℚ) * U * 100^j ≤ z*(denom*2048^n*(111:ℚ)^j) := by
    exact_mod_cast a
  unfold value d
  rw [show n-j+(0+j) = n by omega,div_pow]
  field_simp
  linarith only [c]

theorem scalarIneq (k n j : ℕ) (hj : j ≤ n) :
    value k (n-j) 0 j false ≤ scalar k n * d^j :=
  termIneq _ _ _ _ hj (Finset.le_sup (f:=term k n) (mem_range.mpr (Nat.lt_succ_of_le hj)))

variable {H : Type} [Fintype H] [DecidableEq H]
theorem last (g : H → Paired.Status) :
    tightPrice g false ≤ scalar (ChainBins.count g) (Fintype.card H - ChainBins.count g) *
      d^((cohort g .fresh).card + (cohort g .older).card) := by
  let s := fun j => kind 11 (g j)
  have e := (premiumCounts s).2.2.2
  have j : population s .fresh + population s .older ≤ Fintype.card H - population s .center := by omega
  exact (padded g false).trans (scalarIneq _ _ _ j)

theorem lastTable {T : ℕ → ℕ → ℚ}
    (upper : ∀ k ≤ Fintype.card H, scalar k (Fintype.card H-k) ≤ T 11 k)
    (g : H → Paired.Status) :
    tightPrice g false ≤ T 11 (ChainBins.count g) *
      d^((cohort g .fresh).card + (cohort g .older).card) := by
  refine (last g).trans (mul_le_mul_of_nonneg_right (upper _ (card_le_univ _)) ?_)
  unfold d;positivity

#print axioms last
end
end Uniform2754.ChainGuard
