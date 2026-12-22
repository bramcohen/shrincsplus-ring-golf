import Uniform2754OrderedStartBound
import Uniform2754OrderedStartTicks
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open Finset Direct Contacts Batch
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
set_option Elab.async false

namespace Start

abbrev Ticks := Fin 3 → ℕ → ℕ → Fin 9 → ℕ

def charge (b : Ticks) (k : Fin 3) (n : ℕ) :=
  ∑ j : Fin 44, if j.val < 26 then (∑ m, b k n j.val m) + 1 else 0

/-- The no-triple theorem discharges the first class on early dates. -/
def needed (k : Fin 3) (j : ℕ) (m : Fin 9) :=
  ¬ (m = 0 ∧ 1 < Return.floor k j)

def covers (b : Ticks) :=
  ∀ k n, Active k n → ∀ j, j < 26 → ∀ m, needed k j m →
    commonPrice k n * piece k n j m ≤ (b k n j m : ℚ) / 2^20

theorem cell {b : Ticks} (h : covers b) {k : Fin 3} {n j : ℕ}
    (a : Active k n) (hj : j < 26) (m : Fin 9) :
    commonPrice k n * piece k n j m ≤ (b k n j m : ℚ) / 2^20 := by
  by_cases e : m = 0 ∧ 1 < Return.floor k j
  · obtain ⟨rfl,early⟩ := e
    have hn := a.1
    have z := noTriple (n:=n) (by omega) (by omega : j < 44) early
    exact le_trans (mul_nonpos_of_nonneg_of_nonpos
      (by unfold commonPrice Load.common; positivity) z) (by positivity)
  exact h k n a j hj m e

theorem charge_bound {b : Ticks} (h : covers b) {k : Fin 3} {n : ℕ}
    (a : Active k n) :
    startBill k n (piece k n) ≤ (charge b k n : ℚ) / 2^20 := by
  rw [startBill,charge,Nat.cast_sum,sum_div]
  apply sum_le_sum
  intro j _
  by_cases hj : j.val < 26
  · rw [if_pos hj,if_pos hj,Nat.cast_add,Nat.cast_one,Nat.cast_sum,add_div,
      mul_sum,sum_div]
    exact add_le_add_left (sum_le_sum fun m _ => cell h a hj m) _
  rw [if_neg hj,if_neg hj,Nat.cast_zero,zero_div]

theorem checked {b : Ticks} {S : Fin 3 → ℕ → ℕ} (h : covers b)
    (budget : ∀ k n, Active k n → charge b k n ≤ S k n) :
    StartBound S piece := by
  constructor
  · intro k n _ _ _ j _ m
    exact le_rfl
  intro k i _ a
  exact (charge_bound h a).trans (div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (budget k _ a)) (by positivity))

#print axioms checked

def startAllowance (k : Fin 3) (n : ℕ) := (_root_.Uniform2754.PriceBridge.Deep.schedule k.val n).start

theorem bookedEq (k : Fin 3) (n : ℕ) (a : Active k n) :
    charge _root_.Uniform2754.PriceBridge.Deep.Start.ticks k n = startAllowance k n := by
  have e : _root_.Uniform2754.PriceBridge.Deep.Start.stop k ≤ 74 := by unfold _root_.Uniform2754.PriceBridge.Deep.Start.stop; split_ifs <;> decide
  have lo := a.1
  have hi : n < _root_.Uniform2754.PriceBridge.Deep.Start.stop k := a.2
  obtain _|i := n
  · omega
  exact _root_.Uniform2754.PriceBridge.Deep.Start.checked k ⟨i,by omega⟩ lo hi

theorem fromCells (h : covers _root_.Uniform2754.PriceBridge.Deep.Start.ticks) : StartBound startAllowance piece :=
  checked h fun k n a => (bookedEq k n a).le

#print axioms bookedEq
#print axioms fromCells

end Start
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
