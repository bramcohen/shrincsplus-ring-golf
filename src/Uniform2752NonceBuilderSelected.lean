import Uniform2752NonceBuilderAcross

/-! No independent selected-mark premise. See ReaderBuilderSelected2752. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Uniform2754.Compiler
open CappedWriter (Trial size)
open Uniform2752.Reader.PM
open _root_.Alias29.U2752
open _root_.Alias29.U2752.Signer.Scan
open _root_.Alias29.U2752.Signer.Scan.Attached (Layer selectedWords threeWords count)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5 (PaidKept MarkRead)
open _root_.Alias29.U2754.Images
open ReaderService (TicketRow)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 24000
set_option exponentiation.threshold 10000
set_option synthInstance.maxSize 35000
set_option synthInstance.maxHeartbeats 200000
attribute [local irreducible] Bank.book

namespace ReturnChoice.Source
variable {V : Type} {D : Finset Query} {s : Source V} {l r : Receipt}
  {w v : Trial Empty} {m n : Message} {z y : Signature size} {q : TicketRow.Key}


open LowerLeaf (chains rounds slot markAddr)
open OwnerFinish (winningMark)
open Stores.OwnerOffer.Callback (decoded)
namespace Receipt
variable {b : Layer} {d j : ℕ}

open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5 (selectedBound)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.BuilderReplay (reference)
open _root_.Alias29.U2752.LogHeap.Logical (leaves)
open _root_.Alias29.U2752.Signer.Scan.Attached.Route (row)

theorem At.setupBuilder (al : l.At s w m q z) (a : s.Reached D w m z)
    (hb : Bank.book ⊆ D)
    (pack : s.menu.chainPacket = (UpperWalk.undo s.raw s.hash D).packet hb) :
    TopReplay.CoeffAt l.x.sk s.raw l.x.h ∧ TopReplay.Scheduled s.raw s.hash l.x.h := by
  rw [al.sk,al.hash]
  exact a.builderSetup hb pack

theorem At.readBuilder (al : l.At s w m q z) (a : s.Reached D w m z)
    (hb : Bank.book ⊆ D)
    (pack : s.menu.chainPacket = (UpperWalk.undo s.raw s.hash D).packet hb)
    (hd : d < chains b) (hj : j ≤ rounds b) :
    MarkRead b (l.r.callback b) (slot b d j)
      (((reference s.raw s.hash b ((l.r.lowerStart b).getReg .x11)
        (row l.x.p b)).getD d []).getD j 0) := by
  obtain ⟨co,sched⟩ := al.setupBuilder a hb pack
  obtain ⟨seed,idx,limit⟩ := (l.head.stageAt b).builderInputs
  obtain ⟨_,_,build,keep,_,sel⟩ := l.head.bufferAt b
  have hf : row l.x.p b < leaves b := by
    rw [show leaves b = LowerLeaf.count b by cases b <;> rfl]
    exact (selectedBound l.x.p b).1
  apply (build.referenceMark seed co sched (by rw [idx]; exact limit) hf sel hd hj).move
  intro off ho
  apply keep
  all_goals
    rw [LowerLeaf.mark_nat b (LowerLeaf.slot_lt hd hj) off ho,
      show LowerLeaf.bufferBase b = LowerLeaf.buf b from rfl]
    omega

theorem Shared.builderTree (a : l.Shared r) (b : Layer) :
    (l.r.lowerStart b).getReg .x11 = (r.r.lowerStart b).getReg .x11 := by
  apply BitVec.eq_of_toNat_eq
  rw [(l.head.stageAt b).builderInputs.2.1,(r.head.stageAt b).builderInputs.2.1,a.place]

theorem At.selectedMarksAcross {t : Source V} (al : l.At s w m q z) (ar : r.At t v n q y)
    (left : s.Reached D w m z) (right : t.Reached D v n y)
    (hb : Bank.book ⊆ D)
    (packL : s.menu.chainPacket = (UpperWalk.undo s.raw s.hash D).packet hb)
    (packR : t.menu.chainPacket = (UpperWalk.undo t.raw t.hash D).packet hb)
    (mix : TopReplay.mixed s.raw s.hash = TopReplay.mixed t.raw t.hash)
    (same : l.Shared r) : l.SelectedMarks r := by
  have ref (b : Layer) (tree : Word) (i : ℕ) :
      reference s.raw s.hash b tree i = reference t.raw t.hash b tree i := by
    simp only [reference, mix]
  have both {b : Layer} {d j : ℕ} (hd : d < chains b) (hj : j ≤ rounds b) :
      l.SameMark r b d j := by
    have read := al.readBuilder left hb packL hd hj
    rw [same.builderTree b,same.place,ref] at read
    exact ⟨_,read,ar.readBuilder right hb packR hd hj⟩
  exact ⟨fun _ hi => both hi (Nat.sub_le _ _),fun _ hi => both hi (Nat.sub_le _ _),
    fun i => both i.isLt (Nat.sub_le _ _)⟩

theorem At.selectedMarks (al : l.At s w m q z) (ar : r.At s v n q y)
    (left : s.Reached D w m z) (right : s.Reached D v n y)
    (hb : Bank.book ⊆ D)
    (pack : s.menu.chainPacket = (UpperWalk.undo s.raw s.hash D).packet hb)
    (same : l.Shared r) : l.SelectedMarks r :=
  al.selectedMarksAcross ar left right hb pack pack rfl same

#print axioms At.setupBuilder
#print axioms At.readBuilder
#print axioms Shared.builderTree
#print axioms At.selectedMarksAcross
#print axioms At.selectedMarks
end Receipt
end ReturnChoice.Source
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
