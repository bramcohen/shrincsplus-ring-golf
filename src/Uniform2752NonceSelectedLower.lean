import Uniform2752NonceSelectedTop
import SignLogRetainedReadField2752

/-! Compare only the marks selected by the left callback. See ReaderSelectedLower2752. -/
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

def SameMark (l r : Receipt) (b : Layer) (d j : ℕ) : Prop :=
  ∃ X, MarkRead b (l.r.callback b) (slot b d j) X ∧
    MarkRead b (r.r.callback b) (slot b d j) X

theorem carryMark (l : Receipt) {X : PairWrite.Node} (hd : d < chains b)
    (hj : j ≤ rounds b) (read : MarkRead b (l.r.callback b) (slot b d j) X) :
    MarkRead b (l.r.revealAt b) (slot b d j) X := by
  have keep := l.head.carry l.front l.held b
  apply read.move
  intro off ho
  apply keep
  all_goals
    rw [LowerLeaf.mark_nat b (LowerLeaf.slot_lt hd hj) off ho,
      show LowerLeaf.bufferBase b = LowerLeaf.buf b from rfl]
    omega

theorem SameMark.words (a : l.SameMark r b d j) (hd : d < chains b)
    (hj : j ≤ rounds b) :
    threeWords (l.r.revealAt b) (r.r.revealAt b) (markAddr b (slot b d j)) := by
  obtain ⟨X,left,right⟩ := a
  have u := FoldRound.Represents.parts (l.carryMark hd hj left)
  have v := FoldRound.Represents.parts (r.carryMark hd hj right)
  exact ⟨u.1.trans v.1.symm,u.2.1.trans v.2.1.symm,u.2.2.trans v.2.2.symm⟩

structure SelectedMarks (l r : Receipt) : Prop where
  one : ∀ i, i < 21 → l.SameMark r .ht2 i (53 - (Reveal.digit (l.stop .ht1) i).toNat)
  zero : ∀ i, i < 22 → l.SameMark r .ht1 i (42 - (Reveal.digit (l.stop .ht0) i).toNat)
  owner : ∀ i : Fin 21, l.SameMark r .ht0 i.val (53 - decoded l.replyAt i)

theorem SelectedMarks.bank (a : l.SelectedMarks r) (i : Fin 21) :
    threeWords l.tipAt r.tipAt (winningMark l.replyAt i) :=
  (a.owner i).words i.isLt (Nat.sub_le _ _)

theorem SelectedMarks.upper (a : l.SelectedMarks r)
    (top : ∀ i, i < 22 → selectedWords .ht2 (l.stop .ht2) (r.stop .ht2) i) :
    ∀ k i, i < count k → selectedWords k (l.stop k) (r.stop k) i := by
  intro k i hi
  cases k with
  | ht2 => exact top i hi
  | ht1 => exact (a.one i hi).words hi (Nat.sub_le _ _)
  | ht0 => exact (a.zero i hi).words hi (Nat.sub_le _ _)

theorem At.allSelected (al : l.At s w m q z) (ar : r.At s v n q y)
    (left : s.Reached D w m z) (right : s.Reached D v n y)
    (hb : Bank.book ⊆ D)
    (pack : s.menu.chainPacket = (UpperWalk.undo s.raw s.hash D).packet hb)
    (pl : PaidKept l.x) (pr : PaidKept r.x) (a : l.SelectedMarks r) :
    (∀ k i, i < count k → selectedWords k (l.stop k) (r.stop k) i) ∧
      ∀ j, threeWords l.tipAt r.tipAt (winningMark l.replyAt j) :=
  ⟨a.upper (al.topSelected ar left right hb pack pl pr),a.bank⟩

#print axioms carryMark
#print axioms SameMark.words
#print axioms SelectedMarks.bank
#print axioms SelectedMarks.upper
#print axioms At.allSelected
end Receipt
end ReturnChoice.Source
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
