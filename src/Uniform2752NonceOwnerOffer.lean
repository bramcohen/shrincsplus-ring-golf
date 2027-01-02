import Uniform2752NonceOwnerPeer

/-! See ReaderOwnerOffer2752. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open OwnerRead
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000

variable {x : Paid} {a b i j v : MachineState}

def OwnerRead.D (x : Paid) := OwnerPath.top (PathWire.owner (PathWire.profile x.p))

theorem Live.PairedHit.ownerTrees (hit : Live.PairedHit x a b i j) :
    InTree (D x) i ∧ TreeEq (D x) i j := by
  obtain ⟨h,A,c,L,s,t,eq,view,_,roots,_,done,_,book,other,_⟩ := hit
  have count : h.count = 2^(D x+1) := by
    rw [eq,← Live.routeHeight_eq]
    exact (Live.routeFacts (PathWire.profile x.p)).2.1
  have peer : PeerView x h A c L s t j := ⟨eq,view,roots,book,other⟩
  have safe := inside view count
  have left := OwnerRead.after done safe
  exact ⟨safe.copy left,left.symm.trans (across peer count)⟩

theorem ReturnedOffer.ownerTrees (out : ReturnedOffer x v i) :
    TreeEq (D x) v i ∧ InTree (D x) i ∧
      ∃ j, ModelRun x j ∧ TreeEq (D x) i j := by
  obtain ⟨_,_,m,j,hit,modelRun,run⟩ := out.pairedHit
  obtain ⟨safe,same⟩ := hit.ownerTrees
  rw [run.exactReturn] at safe same
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,sel⟩ := out
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,chosen⟩ := sel
  exact ⟨OwnerRead.before chosen.done safe,safe,j,modelRun,same⟩

#print axioms Live.PairedHit.ownerTrees
#print axioms ReturnedOffer.ownerTrees
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
