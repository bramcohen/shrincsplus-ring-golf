import ReaderOwnerCache2752
import SignLogA5QuarterFill2752

/-! See ReaderOwnerCache2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Cache
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.WordMem
open Alias29.U2752.Signer.Scan
open Stores.Owner (Height)
open Signer.MenuMiss (row degree serial parent)
open Signer.MenuChain (load spec Done)
open Uniform2752.Digest (Place)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

variable {h : Height} {L M N : Finset (Slot h)} {s t u v a : MachineState}
  {q : Hash} {p : Place} {x : Slot h}

theorem Growth.fresh (x : Slot h) (cp : KeptCopy s t)
    (kept : ∀ y ∈ L, Unchanged s t y)
    (born : ∀ a, History q p a L s →
      QuarterBorn q p a t x ∨ HalfBorn q p a (insert x L) t x) :
    Growth q p L (insert x L) s t := by
  have sub : L ⊆ insert x L := fun _ hy => Finset.mem_insert.mpr (.inr hy)
  refine ⟨sub,kept,?_⟩
  intro a old
  refine ⟨copies old.copy cp,?_⟩
  intro y hy
  rcases Finset.mem_insert.mp hy with rfl|mem
  · exact born a old
  · exact old.weaken sub kept mem

theorem otherSlots {hdr : Word} {pair : Signer.MenuChain.Triple × Signer.MenuChain.Triple}
    (cold : x ∉ L) (out : Done s t hdr (addrOf x) pair) :
    ∀ y ∈ L, Unchanged s t y := by
  intro y hy k hk
  have ne : y ≠ x := by rintro rfl; contradiction
  have hi := offset y k hk
  have := span y
  have sep := apart ne
  exact out.frame _ (.inr (by omega)) (by omega)

#print axioms Growth.fresh
#print axioms otherSlots
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Cache
