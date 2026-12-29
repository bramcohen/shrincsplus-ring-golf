import SignLogCapFrame2752

namespace Alias29.U2752.SignerLog.Scan
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64

def Seeded (entry s : MachineState) : Prop :=
  ∀ q : Word, q = 16 ∨ q = 24 → s.getMem q = entry.getMem q

end Alias29.U2752.SignerLog.Scan
