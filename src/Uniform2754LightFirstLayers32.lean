import Uniform2754ChainWarmProofTraceSlice32B1Q0
import Uniform2754ChainWarmProofTraceSlice32B1Q1
import Uniform2754ChainWarmProofTraceSlice32B1Q2
import Uniform2754ChainWarmProofTraceSlice32B1Q3
import Uniform2754ChainWarmProofTraceSlice32B1Q4
import Uniform2754ChainWarmProofTraceSlice32B1Q5
import Uniform2754ChainWarmProofTraceSlice32B1Q6
import Uniform2754ChainWarmProofTraceSlice32B1Q7
import Uniform2754ChainWarmProofTraceSlice32B1Q8
import Uniform2754ChainWarmProofTraceSlice32B1Q9
import Uniform2754LightFirstLayers16

/-! UNTESTED. Ten first layers for width thirty-two, as `first16` for width sixteen. The width thirty-two first cube is
`Cube32B1`, whose layers below ten are the slices `Slice32B1Q0..9`; the middle cube is shared with width sixteen
(`middle16`, the books select the same middle for every width). `square32_transfer` moves the slot square test from
`⟨32,q,e,t,first32,middle16⟩` to any setup whose cubes agree on layers below ten. No `sorry`. -/
namespace WarmCore.Intake.Light.Stream

def first32 : Cube
  | 0 => Slice32B1Q0.sheet
  | 1 => Slice32B1Q1.sheet
  | 2 => Slice32B1Q2.sheet
  | 3 => Slice32B1Q3.sheet
  | 4 => Slice32B1Q4.sheet
  | 5 => Slice32B1Q5.sheet
  | 6 => Slice32B1Q6.sheet
  | 7 => Slice32B1Q7.sheet
  | 8 => Slice32B1Q8.sheet
  | 9 => Slice32B1Q9.sheet
  | _ => fun _ _ => 0

theorem square32_transfer {q e t : Nat} {A B : Cube}
    (a : ∀ l, l < 10 → first32 l = A l) (b : ∀ l, l < 10 → middle16 l = B l)
    (ok : slotSquare ⟨32,q,e,t,first32,middle16⟩ = true) :
    squareGuard ⟨32,q,e,t,A,B⟩ 1 (Setup.state ⟨32,q,e,t,A,B⟩ 1) = true := by
  rw [← slotSquare_eq]
  exact slotSquare_layers a b ok

#print axioms square32_transfer
end WarmCore.Intake.Light.Stream
