import ReaderInstalledForwardTrace2752
import SignLogA5Clear2752

/-! See docs/reduction/ReaderInstalledProducer2752.md §34. -/
namespace Alias29.U2752.Signer.Scan.RingRows.Twin
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.SignerLog.Scan.TargetStages.RowWindow (Charge)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000

variable {s t u v : MachineState} {b d j i n : ℕ}

open Alias29.U2752.SignerLog.Scan.TargetStages (metadata_run)
open Alias29.U2752.SignerLog.Scan (Seeded)
open Stores.RingMeta (SameInputs digitAt)
open Alias29.U2752.SignerLog.Scan.TargetStages (RingFields)
open LogCharge (ExtraFrame RowTrace rowsTraced blocks_price)
attribute [local irreducible] price


open Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5 (Quiet good goodTrans)
open Alias29.U2752.SignerLog.Scan.TargetStages.Issue (ownerStop)
open Uniform2752.Digest (Place)
def ForwardCopiedLog (h : Hash) (d : ℕ) (s u : MachineState) : Prop :=
  ∃ a x, Stores.RingMeta.Ordinary s a ∧ RowInput d 45 a ∧
    ForwardDescentLog h d 44 a x ∧ Start d 1 x ∧ Row2.Output x u d

theorem clearForward (h : Hash) {p : Place} (pos : (s.getMem 4320).toNat = _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Packets.pos p) {entry : MachineState} (l : Entry d s) (r : Entry d t)
    (lo : 4 ≤ d) (hi : d ≤ 6) (eq : SameInputs s t) (guard : t.getByte 5166 = s.getByte 5166)
    (seed : Seeded entry s) (other : Seeded entry t) (legal : Legal d s)
    (digit : (s.getByte (digitAt 45)).toNat ≤ 13) :
    ∃ u v, Cleared h d s t u v ∧ ExtraFrame s u ∧ ExtraFrame t v ∧ (∀ k, RingFields k u) ∧ RowTrace h p d s u ∧ RowTrace h p d t v ∧ ForwardCopiedLog h d s u := by
  obtain ⟨a,i,first⟩ := metadata_run l.pc h
  obtain ⟨b,j,second⟩ := metadata_run r.pc h
  have start := LogCharge.initial first.data l.state l.height lo hi
  have next := LogCharge.initial second.data r.state r.height lo hi
  have common := Common.start eq guard seed other first.data second.data
  obtain ⟨x,y,rows,left,right,bounds,steps⟩ := descendForward h 44 (by decide) start next first.data.entry second.data.entry
    common (fun ne => (ne rfl).elim)
  have pos2 : (t.getMem 4320).toNat = _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Packets.pos p := by rw [eq.packedPos,pos]
  rw [blocks_price first.data l.caps 44 le_rfl] at left right
  obtain ⟨u,lu,cu,ou,extra,physical⟩ := rowsTraced h lo hi first (installedHeader first.data pos) left rows.pc rows.l rows.frame
  obtain ⟨v,rv,cv,ov,otherFrame,trace⟩ := rowsTraced h lo hi second (installedHeader second.data pos2) right rows.other rows.r rows.frame'
  have ok := coverage legal hi l.caps first.data
  have copied := (bounds ⟨ok,lastDigit digit first.data,fun ne => (ne rfl).elim⟩).copy
  exact ⟨u,v,⟨lu,rv,cu,cv,x,y,rows.copied ok ou ov⟩,extra,otherFrame,
    fun k => copied.fields k ou.field ou.sibling,physical,trace,
    a,x,first.data,⟨ok,lastDigit digit first.data,fun ne => (ne rfl).elim⟩,steps,rows.l,ou⟩

#print axioms clearForward
end Alias29.U2752.Signer.Scan.RingRows.Twin
