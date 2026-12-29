import SignLogHT3LeafReturned2752
import SignLogIndexedBootPaths2752
import SignLogIndexedCover2752

/-! See docs/reduction/SignLogIndexedPrice2752.md. -/
namespace Alias29.U2752.LogCap.BootProof
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Alias29.Images.FieldTree (Node)
open Alias29.U2752.Top (root scanFull)
open Signer.TopTokens (mark)
open SignerLog (image sub)
open SignerLog.Scan.TargetStages (OwnerStartup Started startup visit)
open Uniform2752.GiveUp.Phys.LogCapTail (CapActualCover)
set_option autoImplicit false

variable {sk : SecretKey} {m : Message}

def PaidAfterBoot (sk : SecretKey) (m : Message) : Prop :=
  ∀ (h : Hash) (p : Node × Node) (tree : MachineState),
    evalWithAnswerFn h (root scanFull sk) = some p → Returned sk m h p tree →
    OwnerStartup sk m h → Started sk m h (evalWithAnswerFn h (startup sk m)) →
    PaidProgress (tailEntry sk m) tree h (mark p) (visit sk m)

theorem paths_of_price
    (price : ∀ h : Hash, ∃ post : MachineState → Prop,
      FixedSegment image h post (Signer.Entry.treeState (tailEntry sk m)) 609051 4408522852 ∧
      ∀ v, post v → v.pc = 0x1010)
    (paid : PaidAfterBoot sk m) : BootPaths sk m := by
  refine paths ?_ paid
  intro h p pair
  obtain ⟨post,run,ends⟩ := price h
  exact returned_of_price run ends pair

theorem cover_of_top_price
    (price : ∀ h : Hash, ∃ tree tag,
      FixedSegment image h (TopBack (tailEntry sk m) tree tag)
        (Signer.Entry.treeState (tailEntry sk m)) 609051 4408522852)
    (paid : PaidAfterBoot sk m) : CapActualCover sub visit sk m := by
  refine (paths_of_price ?_ paid).actualCover
  intro h
  obtain ⟨tree,tag,run⟩ := price h
  exact ⟨TopBack (tailEntry sk m) tree tag,run,fun _ back => back.pc⟩

#print axioms paths_of_price
#print axioms cover_of_top_price
end Alias29.U2752.LogCap.BootProof
