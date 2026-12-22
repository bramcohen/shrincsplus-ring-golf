import Uniform2754ChainWarmProofTraceSlice16B1Q0
import Uniform2754ChainWarmProofTraceSlice16B1Q1
import Uniform2754ChainWarmProofTraceSlice16B1Q2
import Uniform2754ChainWarmProofTraceSlice16B1Q3
import Uniform2754ChainWarmProofTraceSlice16B1Q4
import Uniform2754ChainWarmProofTraceSlice16B1Q5
import Uniform2754ChainWarmProofTraceSlice16B1Q6
import Uniform2754ChainWarmProofTraceSlice16B1Q7
import Uniform2754ChainWarmProofTraceSlice16B1Q8
import Uniform2754ChainWarmProofTraceSlice16B1Q9
import Uniform2754ChainWarmProofTraceSlice16B7Q0
import Uniform2754ChainWarmProofTraceSlice16B7Q1
import Uniform2754ChainWarmProofTraceSlice16B7Q2
import Uniform2754ChainWarmProofTraceSlice16B7Q3
import Uniform2754ChainWarmProofTraceSlice16B7Q4
import Uniform2754ChainWarmProofTraceSlice16B7Q5
import Uniform2754ChainWarmProofTraceSlice16B7Q6
import Uniform2754ChainWarmProofTraceSlice16B7Q7
import Uniform2754ChainWarmProofTraceSlice16B7Q8
import Uniform2754ChainWarmProofTraceSlice16B7Q9
import Uniform2754LightSquareLayers

namespace WarmCore.Intake.Light.Stream

def first16 : Cube
  | 0 => Slice16B1Q0.sheet
  | 1 => Slice16B1Q1.sheet
  | 2 => Slice16B1Q2.sheet
  | 3 => Slice16B1Q3.sheet
  | 4 => Slice16B1Q4.sheet
  | 5 => Slice16B1Q5.sheet
  | 6 => Slice16B1Q6.sheet
  | 7 => Slice16B1Q7.sheet
  | 8 => Slice16B1Q8.sheet
  | 9 => Slice16B1Q9.sheet
  | _ => fun _ _ => 0

def middle16 : Cube
  | 0 => Slice16B7Q0.sheet
  | 1 => Slice16B7Q1.sheet
  | 2 => Slice16B7Q2.sheet
  | 3 => Slice16B7Q3.sheet
  | 4 => Slice16B7Q4.sheet
  | 5 => Slice16B7Q5.sheet
  | 6 => Slice16B7Q6.sheet
  | 7 => Slice16B7Q7.sheet
  | 8 => Slice16B7Q8.sheet
  | 9 => Slice16B7Q9.sheet
  | _ => fun _ _ => 0

theorem square16_transfer {q e t : Nat} {A B : Cube}
    (a : ∀ l, l < 10 → first16 l = A l) (b : ∀ l, l < 10 → middle16 l = B l)
    (ok : slotSquare ⟨16,q,e,t,first16,middle16⟩ = true) :
    squareGuard ⟨16,q,e,t,A,B⟩ 1 (Setup.state ⟨16,q,e,t,A,B⟩ 1) = true := by
  rw [← slotSquare_eq]
  exact slotSquare_layers a b ok

#print axioms square16_transfer
end WarmCore.Intake.Light.Stream
