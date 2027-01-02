import SignEntry2752
import SignLogImage2752
import Uniform2752KeygenLaunch

namespace Alias29.U2752.SignerLog.HT3Clear
open RiscvZkvm.Rv64
set_option autoImplicit false

def returnedPC (s : MachineState) : Prop := s.pc = 0x1010

end Alias29.U2752.SignerLog.HT3Clear

namespace Alias29.U2752.LogCap.BootProof
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Alias29.U2752.KeygenPath (selfRunUntil)
set_option autoImplicit false

/-- The installed signer's run from tree entry to its first HT3 return. -/
noncomputable def topCall (sk : SecretKey) (m : Message) :=
  selfRunUntil SignerLog.image SignerLog.HT3Clear.returnedPC CYCLE_LIMIT
    (Signer.Entry.treeState (initialState SignerLog.sub .sign (sk, m)))

#print axioms topCall
end Alias29.U2752.LogCap.BootProof
