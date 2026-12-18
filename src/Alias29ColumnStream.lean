import Alias29ColumnInput
import Alias29ColumnLayout
namespace Short2755.Primary.RootGame.Alias29.External.Projection
open Counter92 (Salt)
open _root_.Alias29.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795.Wire
open scoped Classical
noncomputable section
set_option maxHeartbeats 200000
set_option maxRecDepth 2600
set_option exponentiation.threshold 10000

theorem stream (sk : SecretKey) (m : Message) (a : BitVec 256) (i : Word) :
    Startup.stream (initialState candidate .sign (sk,m)) a i = msg (start a + (i.toNat:Salt)) m := by
  exact layoutMsg (initialState candidate .sign (sk,m)) m a i (mData sk m)

theorem readStream (sk : SecretKey) (m : Message) (a : BitVec 256) (i : Word) :
    frame (Startup.stream (initialState candidate .sign (sk,m)) a i) =
      some (start a + (i.toNat:Salt),m) := (congrArg frame (stream sk m a i)).trans (frame_msg _ _)
#print axioms readStream
end
end Short2755.Primary.RootGame.Alias29.External.Projection
