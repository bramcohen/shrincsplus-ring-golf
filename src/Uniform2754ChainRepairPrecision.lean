import Alias29PinAllWays
import Uniform2754ChainRepairGridRead
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Coins

namespace Integers
open Paths _root_.Alias29 _root_.Alias29.CDF

abbrev Sheet := ℕ → ℕ → ℕ
abbrev Profile := ℕ → ℕ → ℕ → ℕ

def U : ℕ := 2^128
def norm (m : ℕ) : ℚ := (m:ℚ)/U
def cash (t : Sheet) := fun k h => norm (t k h)
def paid (F : Profile) : Supply := fun N k d => norm (F N k d)
def ceilQ (m d : ℕ) := (m+d-1)/d

theorem upperQ (m d : ℕ) (w : 0<d) : (m:ℚ)/d ≤ ceilQ m d := by
  have e : m≤ceilQ m d*d := by
    have h := Nat.mod_add_div (m+d-1) d
    have f := Nat.mod_lt (m+d-1) w
    unfold ceilQ
    rw [Nat.mul_comm _ d]
    omega
  rw [div_le_iff₀ (show 0<(d:ℚ) by exact_mod_cast w)]
  exact_mod_cast e

theorem upperScaled (m d : ℕ) (w : 0<d) : norm m/d ≤ norm (ceilQ m d) := by
  unfold norm
  rw [div_right_comm]
  exact div_le_div_of_nonneg_right (upperQ m d w) (Nat.cast_nonneg _)

theorem nn (x : Sheet) (k h : ℕ) : 0≤cash x k h := by unfold cash norm;positivity

def total (F : Profile) : Sheet := fun k h =>
  FastRows.acc (fun d => FastEnd.comb h d * F (k+h) k d) (h+1)

theorem totalEq (F : Profile) (k h : ℕ) :
    cash (total F) k h = ∑ d∈range (h+1), (h.choose d:ℚ)*paid F (k+h) k d := by
  simp only [cash,total,accFast,acc_eq,combEq8,norm,paid,Nat.cast_sum,Nat.cast_mul,mul_div_assoc,sum_div]

theorem accepts (n : ℕ) (F : Profile) (O : Sheet)
    (e : ∀ k h,k+h≤n → total F k h≤O k h) :
    acceptTotals n (paid F) (cash O) := by
  intro N w k l
  have t := totalEq F k (N-k)
  rw [Nat.add_sub_of_le l] at t
  rw [←t]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (e _ _ (by omega))) (Nat.cast_nonneg _)

def alloc (t : Sheet) (N : ℕ) :=
  FastRows.acc (fun i => FastEnd.comb N i * t i (N-i)) (N+1)

theorem allocEq (t : Sheet) (N : ℕ) : allocate (cash t) N = norm (alloc t N) := by
  simp only [allocate,cash,alloc,accFast,acc_eq,combEq8,norm,Nat.cast_sum,Nat.cast_mul,mul_div_assoc,sum_div]

def census (v : ℕ → ℕ) := fun i => norm (v i) / i.factorial
theorem allocateBound (t : Sheet) (v : ℕ → ℕ) (n : ℕ)
    (h : ∀ i≤n,alloc t i≤v i) : ∀ i≤n,allocate (cash t) i ≤ census v i * i.factorial := by
  intro i z
  rw [allocEq,census,div_mul_cancel₀ _ (by positivity)]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (h i z)) (Nat.cast_nonneg _)
#print axioms allocateBound

end Integers
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

