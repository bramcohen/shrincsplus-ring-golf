import LatestWideDefs
namespace Short2755.Primary.TrioCross.Window.Early

set_option maxHeartbeats 8000000
set_option maxRecDepth 9000

theorem subBudgetWide_0 {q : ℕ} (hq : q = 10 ∨ q = 11 ∨ q = 12 ∨ q = 13) (r b : Bool) :
    major (output q r b) (input q r) (ls r) (ys r) ≤ allowanceWide q r b ^ 2 := by
  cases r with
  | false =>
    have heq : output q false b = output q false false ∧
        allowanceWide q false b = allowanceWide q false false := by
      cases b <;> rfl
    rw [heq.1, heq.2]
    rcases hq with rfl | rfl | rfl | rfl <;> decide +kernel
  | true =>
    rcases hq with rfl | rfl | rfl | rfl <;> cases b <;> decide +kernel

#print axioms subBudgetWide_0
end Short2755.Primary.TrioCross.Window.Early
