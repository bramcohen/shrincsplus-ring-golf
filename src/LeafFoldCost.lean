import LeafFoldRun
namespace Alias29.U2752.LeafMark.Fold
open ShrincsGolf
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 5000000
def price (i : Fin 9) : Nat × Nat :=
 if i.val < 4 then (2452,2791)
 else if i.val = 4 then (2656,2989)
 else if i.val = 5 then (2650,2983)
 else if i.val = 6 then (2771,3101)
 else (2765,3095)
theorem exact_price : ∀ i : Fin 9,
  chainSteps .keygen i = (price i).1 ∧
  chainCycles .keygen i = (price i).2 + 42*ORACLE_QUERY_RISCV_CYCLES ∧
  chainSteps .sign i = (price i).1 + 215 ∧
  chainCycles .sign i = (price i).2 + 215 + 42*ORACLE_QUERY_RISCV_CYCLES := by
 decide +kernel
#print axioms exact_price
end Alias29.U2752.LeafMark.Fold
