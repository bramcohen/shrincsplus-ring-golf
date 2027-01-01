import Uniform2754Load15Defs
noncomputable section
namespace Alias29.Integer.Recover.Load15
set_option maxRecDepth 75000
set_option maxHeartbeats 150000000
set_option exponentiation.threshold 1400000
set_option linter.unusedVariables false

theorem q3LLRLLL : Tree.test a3 t3.left.left.right.left.left.left = true := by decide +kernel
theorem q3LLRLLR : Tree.test a3 t3.left.left.right.left.left.right = true := by decide +kernel
theorem q3LLRLL : Tree.test a3 t3.left.left.right.left.left = true :=
  Tree.join _ t3.left.left.right.left.left q3LLRLLL q3LLRLLR
theorem q3LLRLRL : Tree.test a3 t3.left.left.right.left.right.left = true := by decide +kernel
theorem q3LLRLRR : Tree.test a3 t3.left.left.right.left.right.right = true := by decide +kernel
theorem q3LLRLR : Tree.test a3 t3.left.left.right.left.right = true :=
  Tree.join _ t3.left.left.right.left.right q3LLRLRL q3LLRLRR
theorem q3LLRL : Tree.test a3 t3.left.left.right.left = true :=
  Tree.join _ t3.left.left.right.left q3LLRLL q3LLRLR
theorem q3LLRRLL : Tree.test a3 t3.left.left.right.right.left.left = true := by decide +kernel
theorem q3LLRRLR : Tree.test a3 t3.left.left.right.right.left.right = true := by decide +kernel
theorem q3LLRRL : Tree.test a3 t3.left.left.right.right.left = true :=
  Tree.join _ t3.left.left.right.right.left q3LLRRLL q3LLRRLR
theorem q3LLRRRL : Tree.test a3 t3.left.left.right.right.right.left = true := by decide +kernel
theorem q3LLRRRR : Tree.test a3 t3.left.left.right.right.right.right = true := by decide +kernel
theorem q3LLRRR : Tree.test a3 t3.left.left.right.right.right = true :=
  Tree.join _ t3.left.left.right.right.right q3LLRRRL q3LLRRRR
theorem q3LLRR : Tree.test a3 t3.left.left.right.right = true :=
  Tree.join _ t3.left.left.right.right q3LLRRL q3LLRRR
theorem q3LLR : Tree.test a3 t3.left.left.right = true :=
  Tree.join _ t3.left.left.right q3LLRL q3LLRR

#print axioms q3LLR

end Alias29.Integer.Recover.Load15
