import Uniform2752NoncePickedReads
import Uniform2752NonceTopInstalled
import SignLogRetainedBankFrom2752
import HT3CoeffWalk

/-! Compare all 22 selected top records at the retained first callbacks.
See ReaderSelectedTop2752. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Uniform2754.Compiler
open CappedWriter (Trial size)
open Uniform2752.Reader.PM
open _root_.Alias29.U2752
open _root_.Alias29.U2752.Signer.Scan
open _root_.Alias29.U2752.Signer.Scan.Attached (selectedWords)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5 (PaidKept)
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

theorem Receipt.At.commonTopAcross {t : Source V}
    (al : l.At s w m q z) (ar : r.At t v n q y)
    (left : s.Reached D w m z) (right : t.Reached D v n y)
    (hb : Bank.book ⊆ D)
    (packL : s.menu.chainPacket = (UpperWalk.undo s.raw s.hash D).packet hb)
    (packR : t.menu.chainPacket = (UpperWalk.undo t.raw t.hash D).packet hb)
    (mix : TopReplay.mixed s.raw s.hash = TopReplay.mixed t.raw t.hash) :
    evalWithAnswerFn l.x.h (Top.leaves l.x.sk) =
      evalWithAnswerFn r.x.h (Top.leaves r.x.sk) := by
  obtain ⟨_,_,lc,_,_,_,_,_,la,_,lk⟩ := left.fit
  obtain ⟨_,_,rc,_,_,_,_,_,ra,_,rk⟩ := right.fit
  rw [al.hash,al.sk,ar.hash,ar.sk]
  have one := TopReplay.trueLeaf la lk hb lc packL
  rw [mix] at one
  exact one.trans (TopReplay.trueLeaf ra rk hb rc packR).symm

theorem Receipt.At.commonTop (al : l.At s w m q z) (ar : r.At s v n q y)
    (left : s.Reached D w m z) (right : s.Reached D v n y)
    (hb : Bank.book ⊆ D)
    (pack : s.menu.chainPacket = (UpperWalk.undo s.raw s.hash D).packet hb) :
    evalWithAnswerFn l.x.h (Top.leaves l.x.sk) =
      evalWithAnswerFn r.x.h (Top.leaves r.x.sk) :=
  al.commonTopAcross ar left right hb pack pack rfl

theorem Receipt.topPosition (l : Receipt) :
    ((l.stop .ht2).getMem 0x1100).toNat = l.x.p.2.2.2.val :=
  (l.head.stages.two.address l.r l.head.stages.two.keep).leaf.trans l.r.topIndex

theorem Receipt.Shared.topMarks (same : l.Shared r)
    (common : evalWithAnswerFn l.x.h (Top.leaves l.x.sk) =
      evalWithAnswerFn r.x.h (Top.leaves r.x.sk))
    (pl : PaidKept l.x) (pr : PaidKept r.x) :
    ∀ i, i < 22 → selectedWords .ht2 (l.stop .ht2) (r.stop .ht2) i := by
  have pos : l.x.p.2.2.2.val = r.x.p.2.2.2.val := by rw [same.place]
  have header : (l.stop .ht2).getMem 0x1100 = (r.stop .ht2).getMem 0x1100 :=
    BitVec.eq_of_toNat_eq (l.topPosition.trans (pos.trans r.topPosition.symm))
  have leaf : Signer.HT3Coeff.idealLeaf l.x.h (l.x.sk.extractLsb' 128 128) l.x.p.2.2.2.val =
      Signer.HT3Coeff.idealLeaf r.x.h (r.x.sk.extractLsb' 128 128) r.x.p.2.2.2.val := by
    refine (Signer.HT3Coeff.leaf_eq l.x.h l.x.sk l.x.p.2.2.2.isLt).symm.trans ?_
    rw [common,pos]
    exact Signer.HT3Coeff.leaf_eq r.x.h r.x.sk r.x.p.2.2.2.isLt
  obtain ⟨_,_,left⟩ := l.launch.topRun
  obtain ⟨_,_,right⟩ := r.launch.topRun
  intro i hi
  let k := Reveal.Top.width i - 1 - (Reveal.digit (l.stop .ht2) i).toNat
  have small : k < Top.width i := by
    unfold k Reveal.Top.width Top.width
    split <;> omega
  have a := left.marks pl l.head hi small
  have b := right.marks pr r.head hi small
  rw [leaf,pos] at a
  simp only [selectedWords,l.topPosition,pos]
  exact ⟨header,a.1.trans b.1.symm,a.2.1.trans b.2.1.symm,a.2.2.trans b.2.2.symm⟩

theorem Receipt.At.topSelected (al : l.At s w m q z) (ar : r.At s v n q y)
    (left : s.Reached D w m z) (right : s.Reached D v n y)
    (hb : Bank.book ⊆ D)
    (pack : s.menu.chainPacket = (UpperWalk.undo s.raw s.hash D).packet hb)
    (pl : PaidKept l.x) (pr : PaidKept r.x) :
    ∀ i, i < 22 → selectedWords .ht2 (l.stop .ht2) (r.stop .ht2) i :=
  (al.shared ar).topMarks (al.commonTop ar left right hb pack) pl pr

#print axioms Receipt.At.commonTopAcross
#print axioms Receipt.At.commonTop
#print axioms Receipt.topPosition
#print axioms Receipt.Shared.topMarks
#print axioms Receipt.At.topSelected
end ReturnChoice.Source
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
