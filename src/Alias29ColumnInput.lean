import Alias29SignData
namespace Alias29.Images
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
set_option maxRecDepth 3200
set_option maxHeartbeats 250000
theorem withInput (s : MachineState) (sk : SecretKey) (m : Message) :
    At ((s.writeBytesAsWords 0 (bytes sk)).writeBytesAsWords 48 (bytes m)) 48 (bytes m) := by
  have hm : (bytes m).length = 32 := by simp [bytes]
  exact At.loaded (s.writeBytesAsWords 0 (bytes sk)) 48 (bytes m) (by decide) (by rw [hm];decide)

theorem mData (sk : SecretKey) (m : Message) :
    At (initialState candidate .sign (sk,m)) 48 (bytes m) := by
  unfold initialState
  exact withInput (initialMachine.writeBytesAsWords _ _) sk m
#print axioms mData
end Alias29.Images
