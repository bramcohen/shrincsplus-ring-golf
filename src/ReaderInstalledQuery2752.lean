import ReaderInstalledPacket2752
import ReaderInstalledDecode2752
import SignLogRingReadRaw2752

/-! See ReaderInstalledProducer2752 §28. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Uniform2754.Compiler.Tape.ReaderService.Account (deepOperand)
open _root_.Alias29.U2752.Verifier
open _root_.Alias29.U2752.Signer.Scan.RingRows.Twin (pairQuery initial)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

open _root_.Alias29.U2752.Signer.Scan.RingRows (w w_add)

theorem unpackLab (x : Lab) :
    RootWords.Fits (Unpack.node x.val) ∧ RootWords.amount (Unpack.node x.val) = x.val := by
  have bound : x.val < 2^129 := x.isLt
  simp only [RootWords.Fits,RootWords.amount,Unpack.node,BitVec.toNat_ofNat]
  constructor <;> omega

theorem pairDeep (l : Loc) (x y : Lab) {hd lane : BitVec 64}
    (head : hd.toNat = 231 + l.1.val * 2^8)
    (tag : lane.toNat = Bottom.serial l.2.1 l.2.2.1 l.2.2.2) :
    pairQuery hd lane (Unpack.node x.val) (Unpack.node y.val) =
      deepQuery (l,x,y) := by
  have bound : cellVal (l,x,y) < 2^512 :=
    (Bottom.packet l.1 l.2.1 l.2.2.1 l.2.2.2 x y).isLt
  refine query_eq (v := cellVal (l,x,y)) rfl bound ?_
  rw [pairAmount _ _ _ _ (unpackLab x).1 (unpackLab y).1,head,tag,
    (unpackLab x).2,(unpackLab y).2]
  <;> rfl

theorem unaryDeep (l : Loc) (x : Lab) {hd lane : BitVec 64}
    (head : hd.toNat = 231 + l.1.val * 2^8)
    (tag : lane.toNat = Bottom.serial l.2.1 l.2.2.1 l.2.2.2) :
    Unary.query hd lane (Unpack.node x.val) = deepQuery (l,x,0) := by
  have bound : cellVal (l,x,0) < 2^512 :=
    (Bottom.packet l.1 l.2.1 l.2.2.1 l.2.2.2 x 0).isLt
  refine query_eq (v := cellVal (l,x,0)) rfl bound ?_
  rw [unaryAmount _ _ _ (unpackLab x).1,head,tag,(unpackLab x).2]
  simp only [cellVal,Bottom.packet,Fin.val_zero,Nat.zero_mul,Nat.add_zero]

theorem deepLane (j : Bottom.Row) (i : Bottom.Site) (k : Bottom.Degree) :
    (w (initial i.val j.val + 256*k.val)).toNat = Bottom.serial j i k := by
  have hj := j.property
  simp only [w,initial,BitVec.toNat_ofNat,Bottom.serial]
  omega

theorem deepTag (j : Bottom.Row) (i : Bottom.Site) (k : Bottom.Degree) :
    (Unary.tag (w (initial i.val j.val)) k.val).toNat = Bottom.serial j i k := by
  change (w (initial i.val j.val) + w (256*k.val)).toNat = _
  rw [w_add,deepLane]

#print axioms unpackLab
#print axioms pairDeep
#print axioms unaryDeep
#print axioms deepLane
#print axioms deepTag
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
