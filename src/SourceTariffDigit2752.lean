import SourceTariffIndex2752
import Uniform2754RimArithmeticDefPack

/-! SourceLean2752.md, A single central coefficient for the entire Walk tariff. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources.WalkDots
open Finset Polynomial
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open RetainPacked2752.Products
open RetainPacked2752 (descend)
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000
noncomputable section

open Reentry.Uniform2754.HighSource.Rolling.RimArithmetic (packed_digit)
open RetainPacked2752 (pay)

def readSeries (n : ℕ) (f : ℕ → ℕ) (r : ℕ) :=
  RetainPacked2752.add (fun i => f i * r^i) (n+1)

def ticketRead (D a : ℕ) (B : Tickets) (v r : ℕ) :=
  RetainPacked2752.add (fun i => readSeries (D+i) (B v i) r *
    (descend a i * (2048+8*r)^(a-i))) (a+1)

def rankRead (N on : ℕ) (P T : Prices) (v r : ℕ) :=
  RetainPacked2752.add (fun j => pay (P v j)
    (2048^j * (2048+8*r)^(on-j) * readSeries N (fun i => T j (N-i)) r)) (on+1)

def tariffRead (D a on L masks : ℕ) (B : Tickets) (P T : Prices) (z r : ℕ) :=
  RetainPacked2752.add (fun v =>
    pay (rankRead (D+a+L+on) on P T v r) (ticketRead D a B v r)) masks *
    ((2048+1*r)^(L-z) * (2048+8*r)^z)

theorem readSeries_eq (n : ℕ) (f : ℕ → ℕ) (r : ℕ) :
    (seriesTo n f).eval r = readSeries n f r := by
  simp only [seriesTo, eval_finsetSum, eval_mul, eval_pow, eval_X, eval_C, readSeries, add_eq]

theorem readPay (a b : ℕ) : pay a b = a*b := by
  by_cases h : a = 0 <;> simp [pay,h]

theorem tariffRead_eq (D a on L masks : ℕ) (B : Tickets) (P T : Prices) (z r : ℕ) :
    (tariffPoly D a on L masks B P T z).eval r = tariffRead D a on L masks B P T z r := by
  simp only [tariffPoly, ticketPoly, rankPoly, stepWord, reverseRow,
    eval_mul, eval_add, eval_pow, eval_finsetSum, eval_C, eval_X, readSeries_eq,
    tariffRead, rankRead, ticketRead, add_eq, readPay, Nat.mul_assoc]
  refine congrArg₂ Nat.mul (Finset.sum_congr rfl ?_) rfl
  intro v _
  exact Nat.mul_comm _ _

def tariffDigit (D a on L masks : ℕ) (B : Tickets) (P T : Prices) (z : ℕ) :=
  let f := tariffRead D a on L masks B P T z
  let b := (f 1).log2+1
  (f (2^b) >>> (b*(D+a+L+on))) % (2^b)

theorem tariffDigit_eq (D a on L masks : ℕ) (B : Tickets) (P T : Prices) (z : ℕ)
    (hz : z ≤ L) : tariffDigit D a on L masks B P T z = tariffNum D a on L masks B P T z := by
  let M := tariffPoly D a on L masks B P T z
  have hb : M.eval 1 < 2^((M.eval 1).log2+1) := Nat.lt_log2_self
  have h := packed_digit (D+a+L+on) _ M hb
  unfold M at h
  simp only [tariffRead_eq, ← pow_mul] at h
  simp only [tariffDigit, Nat.shiftRight_eq_div_pow]
  exact h.trans (tariffIndex D a on L masks B P T z hz)

#print axioms readSeries_eq
#print axioms readPay
#print axioms tariffRead_eq
#print axioms tariffDigit_eq
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources.WalkDots
