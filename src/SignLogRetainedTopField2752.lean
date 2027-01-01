import SignLogRetainedTopQuery2752

/-! See SignLogRetainedTopColumns2752.md. -/
noncomputable section
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Alias29.U2752.Signer.Scan
open Uniform2752.CountScreen hiding row
open Verifier.Reference.Selected (PlainRun Filled Columns tipPacket)
variable {x : Paid} {d w z s i a t : MachineState} {r : Retained x d w z s i}
  {v : Draw.Entry 3} {j : ℕ}

def Paid.topLeaf (x : Paid) :=
  Signer.HT3Coeff.idealLeaf x.h (x.sk.extractLsb' 128 128) x.p.2.2.2.val

def topOffset (v : Draw.Entry 3) (c : Fin ((layer 3).plain+9)) :=
  (layer 3).start v.word c

theorem DrawRead.topStart (got : DrawRead r 3 (r.pair 3) v) (c : Fin ((layer 3).plain+9)) :
    topOffset v c < Top.width c.val ∧
    topOffset v c + v.word c = Top.width c.val - 1 ∧
    Top.width c.val - 1 - topOffset v c = v.word c := by
  have small := (Draw.readback (show 3 < 4 by decide) got.decoded).2.2.1.1 c
  rw [Top.width_eq c]
  unfold topOffset Uniform2753.CountScreen.Row.start
  omega

theorem Retained.topMark (r : Retained x d w z s i) (hj : j < 13) :
    Alias29.U2752.Verifier.LayerFields.marks r.wire 3 j = BitVec.ofNat 129 (r.fieldAt (112+j)) := by
  have idx : Alias29.U2752.Verifier.LayerFields.index 3 j = 110+j := rfl
  have lt : Alias29.U2752.Verifier.LayerFields.index 3 j < 131 := by omega
  rw [Alias29.U2752.Verifier.LayerFields.marks,dif_pos lt,r.markField]
  change BitVec.ofNat 129 (r.fieldAt (2+Alias29.U2752.Verifier.LayerFields.index 3 j)) = _
  rw [show 2+Alias29.U2752.Verifier.LayerFields.index 3 j = 112+j by omega]

theorem Retained.topLast (r : Retained x d w z s i) :
    r.wire.lastTip.val = r.fieldAt 133 := rfl

theorem Retained.topAbsorb (r : Retained x d w z s i) (c : Fin 9) :
    Alias29.U2752.Verifier.PairsEnd.tip r.wire 3 c = r.fieldAt (112+Alias29.U2752.Verifier.Absorb.index 3 c.val) := by
  have col : Alias29.U2752.Verifier.Absorb.index 3 c.val = 13+c.val := rfl
  have idx : Alias29.U2752.Verifier.LayerFields.index 3 (Alias29.U2752.Verifier.Absorb.index 3 c.val) = 110+Alias29.U2752.Verifier.Absorb.index 3 c.val := rfl
  dsimp only [Alias29.U2752.Verifier.PairsEnd.tip]
  split
  · rw [r.markField]
    change r.fieldAt (2+Alias29.U2752.Verifier.LayerFields.index 3 (Alias29.U2752.Verifier.Absorb.index 3 c.val)) = _
    rw [show 2+Alias29.U2752.Verifier.LayerFields.index 3 (Alias29.U2752.Verifier.Absorb.index 3 c.val) = 112+Alias29.U2752.Verifier.Absorb.index 3 c.val by omega]
  · rw [r.topLast,show 112+Alias29.U2752.Verifier.Absorb.index 3 c.val = 133 by omega]

theorem TopRun.field (run : TopRun x d a t) (paid : PaidKept x) (head : KeptHead r)
    (got : DrawRead r 3 (r.pair 3) v) (c : Fin ((layer 3).plain+9)) :
    BitVec.ofNat 129 (r.fieldAt (112+c.val)) =
      (x.topLeaf.getD c.val []).getD (topOffset v c) 0 := by
  have hc : c.val < 22 := c.isLt
  have value := head.revealedField .ht2 (j := c.val) hc
  change r.fieldAt (112+c.val) = (OwnerCodec.bytes
    (Reveal.Top.value (r.pr.two.first.getMem 0x1100).toNat c.val r.pr.two.first)).toNat at value
  have pos : (r.pr.two.first.getMem 0x1100).toNat = x.p.2.2.2.val :=
    (head.stages.two.address r head.stages.two.keep).leaf.trans r.topIndex
  have digit := head.stages.two.upperDigits (r := r) (e := v) got c
  have selected : Alias29.U2752.Retained.selectedStep r.pr.two.first c.val = topOffset v c := by
    rw [Alias29.U2752.Retained.selectedStep,digit,topOffset,Uniform2753.CountScreen.Row.start,
      ← Top.width_eq c]
    unfold LeafMark.last Top.width
    split <;> rfl
  have stored := Signer.HT3Disclose.stored_iff.mp (run.marks paid head hc (got.topStart c).1)
  rw [pos,Alias29.U2752.Retained.read_eq,selected,stored] at value
  rw [value,show ∀ y, (OwnerCodec.bytes (Signer.HT3Disclose.record y)).toNat = y.toNat
    from Signer.HT3Disclose.joined,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  all_goals rfl

#print axioms DrawRead.topStart
#print axioms Retained.topMark
#print axioms Retained.topLast
#print axioms Retained.topAbsorb
#print axioms TopRun.field
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
end
