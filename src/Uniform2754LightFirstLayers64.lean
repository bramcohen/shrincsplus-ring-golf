import Uniform2754ChainWarmProofTraceSlice64B1Q0
import Uniform2754ChainWarmProofTraceSlice64B1Q1
import Uniform2754ChainWarmProofTraceSlice64B1Q2
import Uniform2754ChainWarmProofTraceSlice64B1Q3
import Uniform2754ChainWarmProofTraceSlice64B1Q4
import Uniform2754ChainWarmProofTraceSlice64B1Q5
import Uniform2754ChainWarmProofTraceSlice64B1Q6
import Uniform2754ChainWarmProofTraceSlice64B1Q7
import Uniform2754ChainWarmProofTraceSlice64B1Q8
import Uniform2754ChainWarmProofTraceSlice64B1Q9
import Uniform2754LightFirstLayers16

/-! UNTESTED. Ten first layers for width sixty-four, as `first16` and `first32`. The width sixty-four first cube is
`Cube64B1`, whose layers below ten are the slices `Slice64B1Q0..9`; the middle cube is the shared `middle16`.
`square64_transfer` moves the slot square test from `⟨64,q,e,t,first64,middle16⟩` to any setup whose cubes agree on layers
below ten. No `sorry`. -/
namespace WarmCore.Intake.Light.Stream

def first64 : Cube
  | 0 => Slice64B1Q0.sheet
  | 1 => Slice64B1Q1.sheet
  | 2 => Slice64B1Q2.sheet
  | 3 => Slice64B1Q3.sheet
  | 4 => Slice64B1Q4.sheet
  | 5 => Slice64B1Q5.sheet
  | 6 => Slice64B1Q6.sheet
  | 7 => Slice64B1Q7.sheet
  | 8 => Slice64B1Q8.sheet
  | 9 => Slice64B1Q9.sheet
  | _ => fun _ _ => 0

theorem square64_transfer {q e t : Nat} {A B : Cube}
    (a : ∀ l, l < 10 → first64 l = A l) (b : ∀ l, l < 10 → middle16 l = B l)
    (ok : slotSquare ⟨64,q,e,t,first64,middle16⟩ = true) :
    squareGuard ⟨64,q,e,t,A,B⟩ 1 (Setup.state ⟨64,q,e,t,A,B⟩ 1) = true := by
  rw [← slotSquare_eq]
  exact slotSquare_layers a b ok

#print axioms square64_transfer
end WarmCore.Intake.Light.Stream
