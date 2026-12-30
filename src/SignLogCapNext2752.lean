import SignLogCapAdvance2752

/-! See docs/reduction/SignLogCapNext2752.md. -/
namespace Alias29.U2752.LogHeads.Bucket.Site
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Signer.Scan.Stores.OwnerOffer (Tree)
open Signer.Scan.Attached (Layer)
open Signer.Scan.Attached.Route.LowerCall (Again parent)
open SignerLog (image)
open SignerLog.Scan.Offers (Arrives)
open SignerLog.Scan.TargetStages.Issue (Prefix ownerStop)
open LogCap.OwnerPass (pad slots)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open Uniform2752.Digest (Place)
open Uniform2752.CountScreen (newCT)
open TopSeek (stateAddr incWord field)
open WordMem (extractWord32_replaceWord32_other extractWord32_replaceWord32_same)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2200000

variable {h : Hash} {p : Place} {b : Bool} {y : RowLabel} {d : Word}
    {z : Site} {s t start : MachineState} {ps : List Word} {xs : List RowLabel}

theorem Advanced.cleared (a : Advanced z s t) : TopSeek.field t 28 = 0 := by
  change (extractWord32 (t.getMem (stateAddr t)) 1).zeroExtend 64 = 0
  have pos : stateAddr t = stateAddr s := congrArg (· + 24) a.frame
  rw [pos,a.stored,incWord,(extractWord32_replaceWord32_same _ _).2] <;> rfl

theorem Advanced.incremented (a : Advanced z s t) (small : (TopSeek.field s 24).toNat + 1 < 2^32) :
    (TopSeek.field t 24).toNat = (TopSeek.field s 24).toNat + 1 := by
  change ((extractWord32 (t.getMem (stateAddr t)) 0).zeroExtend 64).toNat = _
  have pos : stateAddr t = stateAddr s := congrArg (· + 24) a.frame
  have one : (1 : Word).toNat = 1 := rfl
  rw [pos,a.stored,incWord,(extractWord32_replaceWord32_other _ _).2,
    (extractWord32_replaceWord32_same _ _).1,a.index,BitVec.truncate_eq_setWidth,
    BitVec.zeroExtend,BitVec.toNat_setWidth_of_le (by decide),BitVec.toNat_setWidth,
    BitVec.toNat_add_of_lt (by omega),one,Nat.mod_eq_of_lt small]

theorem LowerBlock.next {l : Layer} {c : Fin (newCT (parent l).idx)}
    (a : LowerBlock h l p c b y d start ps xs s []) :
    ∃ w qs t, Arrives h l s t ∧ Reach (.lower l) (Again h l) b y d start ps xs w qs [] ∧
      AtScan (.lower l) w b y qs d [] ∧ LowerFrame l p c w qs ∧ Advanced (.lower l) w t := by
  obtain ⟨w,qs,⟨k,path⟩,seen,scan,frame⟩ := a
  obtain ⟨t,n,exit,_,adv⟩ := scan.empty h
  exact ⟨w,qs,t,⟨k+n,path.trans exit⟩,seen,scan,frame,adv⟩

theorem OwnerBlock.next {l : Tree} {c : Fin (newCT 0)} {reserve budget : ℕ}
    (a : OwnerBlock h l p c b y d start ps xs (18+reserve) (s,budget) []) :
    ∃ w qs t i, Prefix image h ownerStop s t i ∧ i+reserve ≤ budget ∧
      pad t = pad s ∧ slots t = slots s ∧
      Reach (.owner l) (resumed h l) b y d start ps xs w qs [] ∧
      AtScan (.owner l) w b y qs d [] ∧ OwnerFrame l p c w qs ∧ Advanced (.owner l) w t := by
  obtain ⟨w,qs,k,path,room,refusals,credit,seen,scan,frame,_⟩ := a
  obtain ⟨t,n,exit,limit,adv⟩ := scan.empty h
  change k + 38*0 + (18+reserve) ≤ budget at room
  have addr : stateAddr w = 0x101058 := by
    unfold stateAddr
    rw [frame.node]
    rfl
  refine ⟨w,qs,t,k+n,path.trans exit,by omega,?_,?_,seen,scan,frame,adv⟩
  · refine Eq.trans ?_ refusals
    unfold pad
    rw [adv.keep _ (by rw [addr]; decide)]
  · refine Eq.trans ?_ credit
    unfold slots Signer.Scan.Stores.OwnerOffer.count
    rw [WordMem.getWord32_eq,WordMem.getWord32_eq,adv.keep _ (by rw [addr]; decide)]

end Alias29.U2752.LogHeads.Bucket.Site
