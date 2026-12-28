import Uniform2752JoinCall
import Uniform2752JoinHeader
import Uniform2752JoinTip
import TopHashStore

/-! Lower tip, from its entry to the insertion block. The input relation
names the frame header, tree word, triple and list length. -/

namespace Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Tip.JoinTip
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.JoinProducer Uniform2752.JoinHeap
open Uniform2752.JoinPackets (Body Producer)
open LowerFrames (tipPC)
open TopHash (tipState tipHeader tipWords nonce triple start slot)
open RingRows (Run)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 17000

structure Input (s : MachineState) (p : Producer) (b : Body) : Prop where
  base : (TopHash.header s).toNat = Uniform2752.JoinHeader.base p
  index : s.getMem 0x2008 = p.tree
  x : (s.getMem (triple s + 16)).toNat ≤ 1
  y : (s.getMem (triple s + 40)).toNat ≤ 1
  mask : (s.getMem (triple s + 16)).toNat + 2*(s.getMem (triple s + 40)).toNat +
    4*(s.getMem (triple s + 64)).toNat = b.2.1.val
  a0 : s.getMem (triple s) = b.2.2 0
  a1 : s.getMem (triple s + 8) = b.2.2 1
  b0 : s.getMem (triple s + 24) = b.2.2 2
  b1 : s.getMem (triple s + 32) = b.2.2 3
  c0 : s.getMem (triple s + 48) = b.2.2 4
  c1 : s.getMem (triple s + 56) = b.2.2 5

variable {s : MachineState} {p : Producer} {b : Body} {n : Nat}

theorem from_count (count : (start s).toNat + 32*n = (TopHash.slot s).toNat) :
    (nonce s).toNat = n := by
  change ((TopHash.slot s - start s) >>> (5 : Nat)).toNat = n
  rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,BitVec.toNat_sub]
  omega

theorem Input.query_eq (h : Input s p b) (pick : (nonce s).toNat = b.1.val) :
    tipHeader s = initial p b ∧ TopHash.packet (tipWords s) =
      ⟨0,Uniform2752.JoinPackets.packet {p with kind := 1} b⟩ := by
  have tag : tipHeader s = initial p b :=
    Uniform2752.JoinHeader.assemble p b _ _ _ _ _ h.base pick h.x h.y h.mask
  have w : tipWords s = Uniform2752.JoinPackets.words {p with kind := 1} b := by
    funext i
    match i with
    | 0 => exact tag
    | 1 => exact h.index
    | 2 => exact h.a0
    | 3 => exact h.a1
    | 4 => exact h.b0
    | 5 => exact h.b1
    | 6 => exact h.c0
    | 7 => exact h.c1
    | j+8 =>
      change 0 = (if h : j+6 < 6 then b.2.2 ⟨j+6,h⟩ else 0)
      rw [dif_neg (by omega)]
  refine ⟨tag,?_⟩
  rw [w]
  rfl

theorem issue {l : Layer} {T : Tree} {j : Nat} (q : Hash) (f : Tree.Prepare)
    (hl : T.layer = layer l) (lo : leaves T.layer ≤ j) (hi : j < 2*leaves T.layer)
    (pc : s.pc = tipPC l) (ready : TopHash.TipReady s)
    (count : (start s).toNat + 32*n = (TopHash.slot s).toNat) (small : n < 8)
    (input : Input s (T.producer j) (firstBody f q j n)) :
    ∃ t a, Run q s t (blocks l) ∧ Parsed l t a ∧ TopHash.Frame s t ∧
      (t.getReg .x17).toNat = n ∧
      Uniform2752.JoinClean.node
        ((Uniform2752.JoinClean.scan T f).read (table q) j (T.tip f (table q) j n)) =
        (t.getReg .x13,t.getReg .x15) := by
  have pick := from_count count
  obtain ⟨tag,queryEq⟩ := input.query_eq (pick.trans (Nat.mod_eq_of_lt small).symm)
  let u := tipState s (tipPC l)
  let a := table q (Uniform2752.JoinPackets.packet {T.producer j with kind := 1}
    (firstBody f q j n))
  let z := writeHash u a
  have op := ready.lower_call pc
  have hash : Run q u z 1 := by
    have eq : q (hashInput u) = a := by
      unfold u
      rw [op.input,queryEq]
      rfl
    unfold z
    rw [← eq]
    exact .hash op.op op.ports.mode op.valid (by unfold u;rw [op.input];rfl)
  obtain ⟨answer,frame⟩ := op.answer a
  have data : Answer z a := ⟨answer.mode,answer.src,answer.bytes,answer.dst,answer.radix,answer.words⟩
  have here : z.pc = tipPC l + 124 := by
    change tipPC l + 120 + 4 = _
    rw [BitVec.add_assoc]
    rfl
  obtain ⟨t,last,out,keep⟩ := finish q here data
  have tagEq : z.getReg .x9 = initial (T.producer j) (firstBody f q j n) :=
    (TopHash.lower_regs l s).1.trans tag
  have treeEq : z.getMem 0x2008 = (T.producer j).tree := frame.tree.trans input.index
  rw [tagEq,treeEq] at out
  unfold a at out
  rw [second_eq f q n hl lo hi] at out
  refine ⟨t,_,?_,out,frame.trans ⟨?_,keep.mem,keep.index⟩,?_,?_⟩
  · have cost : 0 + (1 + (blocks l - 1)) = blocks l := by cases l <;> rfl
    exact cost ▸ Run.trans (.steps op.prep) (hash.trans last)
  · intro r hr
    apply keep.keep
    intro bad
    apply hr
    simp only [clobber,List.mem_cons,List.not_mem_nil,or_false] at bad
    rcases bad with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  · have eq : z.getReg .x17 = nonce s := (TopHash.lower_regs l s).2
    rw [keep.keep .x17 (by decide),eq,pick]
  · rw [out.lo,out.hi]
    exact parsed hl lo _

#print axioms Input.query_eq
#print axioms issue
end
end Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Tip.JoinTip
