import Uniform2754OrderedGapRemainder

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open Finset Contacts Cover Batch Direct RepairTotal
open scoped Classical
noncomputable section
set_option maxHeartbeats 23000000
set_option maxRecDepth 36000

namespace Adjusted

/-- Extra ticks for dates 16 through 25, in width order. -/
def supplement : ℕ → List ℕ
  | 0 => [8,8,800,1600,12000,2200,1800,2000,6500,2700]
  | 1 => [4,4,12,12,350,100,80,48,420,210]
  | 2 => [4,4,4,4,50,20,20,20,120,150]
  | _ => []

def book (k n : ℕ) := (Dated.book k n).mapIdx fun j x =>
  if j < 4 then x else if j < 16 then x-x/128 else x + (supplement k)[j-16]?.getD 0

def plan (k : Fin 3) (n : ℕ) := (book k.val n).sum
def invoice (k : Fin 3) (n : ℕ) := plan k n + tailFee k n
def price57 (k : Fin 3) (n j : ℕ) : ℚ := (((book k.val n)[j]?.getD 0 : ℕ) : ℚ) / 2^20

theorem summed : RepairTotal.ticks plan = 501157777 := by decide +kernel

theorem total : RepairTotal.ticks invoice = 501217897 := by
  unfold RepairTotal.ticks invoice
  simp only [sum_add_distrib]
  exact congrArg₂ Nat.add summed tailFee_sum

theorem paid
    (lines : ∀ k n, 29 ≤ n → n ≤ 73 → Active k n → ∀ j, j < 26 →
      individual57 k n j (price57 k n j) ∨ word57 k n j (price57 k n j)) :
    BeforePaid invoice := by
  apply EarlyGap.paid
  apply schedule_covered book
  intro k n lo hi a j hj
  exact (lines k n lo hi a j hj).elim (individual57.bound lo hi) (word57.bound lo hi)

#print axioms total
#print axioms paid
end Adjusted
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
