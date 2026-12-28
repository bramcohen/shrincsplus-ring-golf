import Uniform2752JoinTipLoop
import Uniform2752JoinFilter

/-! Convert the physical doubleword records of the full leaf to the
32-bit pointer and flag interface of tip_out. -/

namespace Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Tip.JoinTip
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.JoinProducer
open Uniform2752.JoinPackets (Body)
open Uniform2752.JoinClean (Value)
open TopHash (start slot)
open TopBatch (read tips)
open HT3.Matched (old)
open JoinExtend (Records)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 12000

theorem read_word (s : MachineState) (a : Word) (al : a.toNat % 8 = 0) (k : Nat) :
    read s (a.toNat+k) = (TopSeek.word s a k).toNat := by
  rw [TopSeek.word_eq_getWord32 al,BitVec.zeroExtend,BitVec.toNat_setWidth_of_le (by decide)]
  have eq : TopBatch.w (a.toNat+k) = a + BitVec.ofNat 64 k := by
    rw [← show TopBatch.w a.toNat + BitVec.ofNat 64 k = TopBatch.w (a.toNat+k)
      from bv_ofNat_add _ _]
    rw [show TopBatch.w a.toNat = a by simp [TopBatch.w]]
  rw [TopBatch.read,eq]

theorem tips_mem {x a n : Nat} (hx : x ∈ tips a n) : ∃ i < n, x = a+32*i := by
  induction n generalizing a with
  | zero => simp [tips] at hx
  | succ n ih =>
    rw [tips,List.mem_cons] at hx
    rcases hx with e | m
    · exact ⟨0,by omega,by omega⟩
    obtain ⟨i,hi,rfl⟩ := ih m
    exact ⟨i+1,by omega,by omega⟩

variable {s t : MachineState} {d n : Nat}

theorem clear {A : List Body} {g : Body → Value} (r : JoinExtend.Records s g A)
    (al : (start s).toNat % 8 = 0)
    (bound : (start s).toNat + 32*A.length ≤ 2^24) :
    ∀ x ∈ tips (start s).toNat A.length, read s (x+28) = 0 := by
  intro x hx
  obtain ⟨i,hi,rfl⟩ := tips_mem hx
  have addr : (old s i).toNat = (start s).toNat + 32*i := by
    rw [old,BitVec.toNat_add,BitVec.toNat_ofNat]
    omega
  rw [← addr,read_word s _ (by omega)]
  change ((extractWord32 (s.getMem (old s i+24)) 1).zeroExtend 64).toNat = 0
  rw [(r i hi).2]
  rfl

structure Buffer (s : MachineState) (n d : Nat) : Prop where
  before : (s.getReg .x4).toNat+64 ≤ (start s).toNat
  aligned : (start s).toNat % 8 = 0
  ptr : (TopSeek.field s 48).toNat = d
  out : d%4 = 0
  room : (start s).toNat + 32*n ≤ d
  limit : d+4*n ≤ 2^24

theorem Buffer.move {cap : Nat} (b : Buffer s n d) (r : Layout s cap) (p : Preserved s t)
    (le : (start s).toNat ≤ (TopHash.slot s).toNat) : Buffer t n d := by
  refine ⟨by rw [p.base,p.startEq];exact b.before,by rw [p.startEq];exact b.aligned,
    ?_,b.out,by rw [p.startEq]; exact b.room,b.limit⟩
  have lo := r.ready.nodeFrame.lo
  have bound := b.before
  have small := (TopHash.slot s).isLt
  have add : (s.getReg .x4+48).toNat = (s.getReg .x4).toNat + 48 := by
    rw [BitVec.toNat_add_of_lt (by change (s.getReg .x4).toNat + 48 < 2^64; omega)];rfl
  have ne : s.getReg .x4+48 ≠ s.getReg .x4 := by intro e;rw [e] at add;omega
  change ((extractWord32 (t.getMem (t.getReg .x4+48)) 0).zeroExtend 64).toNat = _
  rw [p.base,p.mem _ (.inr (by omega)) ne (.inl (by omega))]
  exact b.ptr

theorem Buffer.tip (b : Buffer s n d) (r : Layout s n)
    (count : (start s).toNat + 32*n = (TopHash.slot s).toNat) :
    TopBatch.Tip s (s.getReg .x4).toNat (start s).toNat n d := by
  have al := r.ready.nodeFrame.align
  have lo := r.ready.nodeFrame.lo
  have sep := b.before
  have room := b.room
  have limit := b.limit
  refine ⟨⟨by simp [TopBatch.w],by omega,by omega⟩,?_,by omega,?_,?_,?_,?_,
    by have := b.aligned;omega,b.out,by omega,b.room,b.limit⟩
  · exact beq_eq_false_iff_ne.mp r.nonroot
  · rw [read_word _ _ al]
    have eq := beq_iff_eq.mp r.leaf
    exact congrArg BitVec.toNat eq
  · have e := read_word s _ al 0
    change read s ((s.getReg .x4).toNat+0) =
      ((extractWord32 (s.getMem (s.getReg .x4+0#64)) 0).zeroExtend 64).toNat at e
    rw [BitVec.add_zero] at e
    exact e
  · rw [read_word _ _ al,count]
    change ((extractWord32 (s.getMem (s.getReg .x4+0#64)) 1).zeroExtend 64).toNat = _
    rw [BitVec.add_zero];rfl
  · rw [read_word _ _ al];exact b.ptr

#print axioms clear
#print axioms Buffer.tip
end
end Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Tip.JoinTip
