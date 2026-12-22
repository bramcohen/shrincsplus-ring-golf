import Uniform2753Geometric
import Uniform2753Sides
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

namespace SheetMass

open GapEdges

open LateCount LateCount.Full Paired Return.OrbitBill
variable {j : ℕ} {A : Ticket → Bucket n → Prop}

open Forest Forest.Walk

variable {g : ℕ} {y : ℤ} {p : ℚ}

open Arrival
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.Census

namespace SideBudget
set_option exponentiation.threshold 512
abbrev num := Sides.costNum

def term (g : ℕ) := simplePrice 1 g * ((num g:ℚ) / 2^320)
def upto : ℕ → ℚ
  | 0 => 0
  | n+1 => term (n+1) + upto n

theorem totalEq (n : ℕ) : ∑ g ∈ Icc 1 n, term g = upto n := by
  induction n with
  | zero => simp [upto]
  | succ n ih =>
    have eq : Icc 1 (n+1) = insert (n+1) (Icc 1 n) := by
      ext i
      simp only [mem_insert,mem_Icc]
      omega
    rw [eq,sum_insert (by simp),ih,upto]

def limit : ℚ := 181303504/10^22
theorem total : ∑ g ∈ Icc 1 28, term g ≤ limit := by
  rw [totalEq]
  decide +kernel

theorem collapse (A : ℚ) (nn : 0 ≤ A) (cost : ℕ → ℚ)
    (h : ∀ g ∈ Icc 1 28, cost g = (num g : ℚ)/2^320) :
    ∑ g ∈ Icc 1 28, simplePrice A g * cost g ≤ A * limit := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left total nn)
  rw [mul_sum]
  apply le_of_eq
  refine sum_congr rfl fun g hg => ?_
  rw [h g hg]
  unfold term simplePrice
  ring
#print axioms collapse
end SideBudget
end SheetMass
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
