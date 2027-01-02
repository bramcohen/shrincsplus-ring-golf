import LatestWideDefs
namespace Short2755.Primary.TrioCross.Window.Early

set_option maxHeartbeats 8000000
set_option maxRecDepth 9000

theorem subBudgetWide_2 {q : ℕ} (hq : q = 20 ∨ q = 21 ∨ q = 22) (r b : Bool) :
    major (output q r b) (input q r) (ls r) (ys r) ≤ allowanceWide q r b ^ 2 := by
  cases r with
  | false =>
    have heq : output q false b = output q false false ∧
        allowanceWide q false b = allowanceWide q false false := by
      cases b <;> rfl
    rw [heq.1, heq.2]
    rcases hq with rfl | rfl | rfl <;> decide +kernel
  | true =>
    rcases hq with rfl | rfl | rfl <;> cases b <;> decide +kernel

#print axioms subBudgetWide_2
end Short2755.Primary.TrioCross.Window.Early
