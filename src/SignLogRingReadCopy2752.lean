import SignLogA5Front2752
import SignLogRingReadSearch2752
import SignLogRingReadRun2752
import SignLogRingReadWire2752

/-! See docs/reduction/SignLogRingRead2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Verifier
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

namespace RowRead
open Alias29.U2752.Signer.Scan
open Uniform2752.Digest (Accepted)
open Verifier.Unary (Node)
open Verifier.Descriptors (profileIndex)
variable {A : Accepted} {h : Hash} {sig : Wire.Sig2752 (profileIndex A)}

open RingRows (Frame Safe addr degree width w)
open RingRows.LogCharge (siblingTag guardTag Tags)
open RingRows.Twin (initial atWord cell labelAt closeAt closePlain Computed
  target capRad RowWay PrefixCells RowInput DescentLog parentAt labelPair)
variable {s t u v : MachineState} {d j k : ℕ}

open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open RingRows.Twin (cellSlot slot_source label_source loc)
open Attached.Route (height)

theorem copyWords {p q : Word}
    (eq : ∀ k, Row2.Lane k → t.getMem (p+k) = s.getMem (q+k)) :
    ordinaryNode t p = atWord s q := by
  have low := eq 0 (.inl rfl)
  rw [BitVec.add_zero,BitVec.add_zero] at low
  unfold ordinaryNode Signer.MenuChain.load atWord
  rw [low,eq 8 (.inr (.inl rfl)),eq 16 (.inr (.inr rfl))]

variable {x : Paid} {d₀ w₀ z₀ i a b : MachineState}

theorem surface (r : Retained x d₀ w₀ z₀ s i) (out : Row2.Output t u d)
    (kept : KeptCopy u a) (copy : KeptCopy a s) : Surface r.a r.wire 1 t := by
  have allCopy : KeptCopy u s :=
    ⟨kept.inputs.trans copy.inputs,fun q lo hi => (copy.labels q lo hi).trans (kept.labels q lo hi)⟩
  constructor
  · intro _
    rw [guard r allCopy]
    exact copyWords out.field
  · intro m lo hi
    rw [mark r allCopy m (by omega) hi,cellSlot]
    have data := copyWords (out.sibling (m-2) (by omega))
    rw [slot_source,show m-2+2 = m by omega] at data
    exact data

theorem copiedLabel (out : Row2.Output t u d) (last : RingRows.Start d 1 t)
    (kept : KeptCopy u a) (m : ℕ) (hi : m < 8*2^d) :
    ordinaryNode a (Row2.dst .labels m) = labelAt t 2 m := by
  have size := Nat.pow_le_pow_right (n := 2) (by decide) last.hi
  apply copyWords
  intro k lane
  have bound := lane.bounds.1
  have room : 0x44000 ≤ (Row2.dst .labels m+k).toNat ∧
      (Row2.dst .labels m+k).toNat < 0x48000 := by
    rw [Row2.dst,Row2.word,BitVec.toNat_add,BitVec.toNat_ofNat]
    omega
  rw [kept.labels _ room.1 room.2,out.label m hi k lane,label_source last]
  rfl

variable {d' w' z : MachineState} {y : ℕ}

theorem fromLog (f : Front x d' w' y u z a b) (launch : Launch x d' w')
    (log : StoredLog x.h x.p z a) : Recorded x a := by
  refine ⟨d',w',y,u,z,b,f,launch,?_⟩
  intro d₀ w₀ z₀ s i r copy
  obtain ⟨v,⟨m,t,meta,input,path,last,out⟩,kept⟩ := log
  have eq := depth_eq r
  rw [← eq] at path input last out
  exact ⟨labelAt t 2,replay path (params r f launch meta) input
    (surface r out kept copy),copiedLabel out last kept⟩

#print axioms copyWords
#print axioms surface
#print axioms copiedLabel
#print axioms fromLog
end RowRead
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
