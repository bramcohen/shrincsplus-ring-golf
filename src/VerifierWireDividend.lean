import Wire2752HighStride
namespace Alias29.U2752.Verifier.FixedWire
open ShrincsGolf
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 25000
def stride (i : Nat) := ((List.range i).map fun j => (fixed (j+1)).getD 0 0).prod
variable {k : Fin 4}
theorem stride_layout (k : Fin 4) (i : Nat) (hi : i ≤ 143) :
  stride i = Wire.highStart (Wire.layout k) (i+1) := by
 rcases hi.eq_or_lt with rfl | lt
 · have e := Wire.highStart_path k 0
   simp only [Fin.val_zero, Nat.add_zero, List.range_zero, List.map_nil, List.prod_nil,
    Nat.mul_one] at e
   exact e.symm
 · exact (Wire.highStart_fixed k ⟨i,lt⟩).symm
#print axioms stride_layout
end Alias29.U2752.Verifier.FixedWire
