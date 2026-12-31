import Alias29PkExecution
namespace Alias29.Images.Tree
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base Startup
noncomputable section
set_option maxRecDepth 3400
set_option maxHeartbeats 100000
inductive Mode where
 | key
 | sign
def Mode.image : Mode → Image | .key => Keygen.image | .sign => Sign.image
def Mode.base : Mode → Word | .key => Keygen.PC_CODE_ht_tree | .sign => Sign.PC_CODE_ht_tree
theorem code (m : Mode) : CodeAt m.image m.base (unpack 32 87 Sections.CODE_ht_tree) := by
 cases m
 · exact Sections.keygen_CODE_ht_tree_at
 · exact Sections.sign_CODE_ht_tree_at
variable {sk : SecretKey} {msg : Message} {t : MachineState}
variable {A : Type} (d : Plan A) (ctx : A → MachineState → Prop)
variable {d ctx}
end
end Alias29.Images.Tree
