import Alias29CheckBlocks
import Alias29HotSelect
import Alias29ReadWords
namespace Alias29.Digest
set_option maxHeartbeats 16000
end Alias29.Digest
namespace Alias29.Images.Check
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Hot
set_option maxHeartbeats 140000
def Words (s : MachineState) (a : BitVec 256) :=
 s.getMem 4160 = a.extractLsb' 0 64 ∧ s.getMem 4168 = a.extractLsb' 64 64 ∧
 s.getMem 4176 = a.extractLsb' 128 64 ∧ s.getMem 4184 = a.extractLsb' 192 64
end Alias29.Images.Check
