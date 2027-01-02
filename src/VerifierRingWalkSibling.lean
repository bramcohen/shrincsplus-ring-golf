import VerifierRingWalkModel

/-! A sibling pass establishes the exact ordered children and
transports all later inputs to the next pair, or to PC 7260. -/
namespace Alias29.U2752.Verifier.RingWalk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.Digest (Accepted good)
open Forward (value rowCap slot)
open Unary (Node)
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 1100000
attribute [local irreducible] Forward.item Forward.serial

def scratch := Reg.x3 :: RingSibling.scratch

structure Keep (s t : MachineState) : Prop where
  regs : RegsPreserved scratch s t
  mem : ∀ p, RingSibling.Safe p → t.getMem p = s.getMem p

structure Known (a : Accepted) (d : Inputs) (s : MachineState) : Prop where
  limit : ∃ y, s.getReg .x24 = Forward.serial y + 8704
  head : s.getMem 4096 = d.header
  nonce : s.getReg .x30 = d.nonce
  rows : ∀ i, i < 46 → Forward.Position a i (s.getMem (slot i))
  marks : ∀ i, i < 46 → label (RingSibling.mark s i) = d.mark i

structure Ready (a : Accepted) (d : Inputs) (s : MachineState) (i : Nat) (x : Node) : Prop
    extends Known a d s where
  pc : s.pc = 7040
  ptr : RingSibling.Pointers s i
  ports : RingSibling.Ports s
  active : owner s = x

variable {a : Accepted} {s t u v : MachineState} {h : Hash} {i j n m : Nat} {w : Word} {d : Inputs} {x : Node} {p : Node × Node}

theorem Keep.trans (f : Keep s t) (g : Keep t u) : Keep s u :=
  ⟨fun r hr => (g.regs r hr).trans (f.regs r hr),
   fun p hp => (g.mem p hp).trans (f.mem p hp)⟩

theorem Keep.sibling (r : RingSibling.Done h s t i) : Keep s t :=
  ⟨fun a ha => r.regs a (fun e => ha (List.mem_cons_of_mem _ e)),r.mem⟩

theorem Keep.pair (r : RingPair.Done h s t i) : Keep s t := by
  refine ⟨?_,r.mem⟩
  intro a ha
  cases a <;> first | exact absurd (by decide) ha | exact r.regs _ (by decide)

theorem Keep.unary (r : Unary.Keep s t) : Keep s t := by
  refine ⟨?_,r.mem⟩
  intro a ha
  cases a <;> first | exact absurd (by decide) ha | exact r.regs _ (by decide)

private theorem safeMark (hi : i < 46) (off : Word) (ho : off.toNat ≤ 16) :
    RingSibling.Safe (RingSibling.address i + off) := by
  right;right;right
  rw [RingSibling.address,BitVec.toNat_add,BitVec.toNat_ofNat]
  omega

theorem Keep.mark (k : Keep s t) (hi : i < 46) :
    RingSibling.mark t i = RingSibling.mark s i := by
  have f := safeMark hi 0#64 (by decide)
  rw [BitVec.add_zero] at f
  rw [RingSibling.mark,RingSibling.mark,k.mem _ f,
    k.mem _ (safeMark hi 8 (by decide)),k.mem _ (safeMark hi 16 (by decide))]

theorem Known.keep (f : Known a d s) (k : Keep s t) : Known a d t := by
  obtain ⟨y,lim⟩ := f.limit
  refine ⟨⟨y,(k.regs _ (by decide)).trans lim⟩,(k.mem _ (by decide)).trans f.head,
    (k.regs _ (by decide)).trans f.nonce,?_,?_⟩
  · intro j hj
    rw [k.mem _ (.inr (.inr (.inr (by rw [Forward.slot_nat hj]; omega))))]
    exact f.rows j hj
  · intro j hj
    rw [k.mark hj,f.marks j hj]

theorem Ready.sibling_value (f : Ready a d s i x) (hi : i < 46) (h : Hash) :
    label (RingSibling.result h s i) =
      Unary.ordinary h d.header (otherBase a i) (value a i) (d.mark i) := by
  have pos := f.rows i hi
  have digit : RingSibling.digit (s.getMem (slot i)) = value a i := pos.value
  simp only [RingSibling.result,climb,other_base pos hi,digit,f.head,f.marks i hi]

theorem Ready.arrange (f : Ready a d s i x) (hi : i < 46) (r : RingSibling.Done h s t i) :
    children t = ordered h a d i x := by
  have pos := f.rows i hi
  have side := f.sibling_value hi h
  have home : label (RingSibling.node s) = x := f.active
  by_cases dir : RingSibling.direction (s.getMem (slot i)) = 0
  · simp only [children,owner,r.left,r.right,RingSibling.leftLabel,RingSibling.rightLabel,
      if_pos dir,home,side,ordered,if_pos ((turn pos).mp dir)]
  · simp only [children,owner,r.left,r.right,RingSibling.leftLabel,RingSibling.rightLabel,
      if_neg dir,home,side,ordered,if_neg (mt (turn pos).mpr dir)]

theorem Ready.sibling (f : Ready a d s i x) (hi : i < 46) (h : Hash) :
    ∃ t, Run h s t (siblingSteps a i) (value a i) ∧ Keep s t ∧
      RingSibling.Next t i ∧ RingSibling.Ports t ∧ children t = ordered h a d i x := by
  obtain ⟨t,r,seg,e⟩ := RingSibling.execute h f.pc f.ptr hi f.ports
  exact ⟨t,sibling_run (f.rows i hi) seg e,Keep.sibling r,r.next,r.ports,f.arrange hi r⟩

end Alias29.U2752.Verifier.RingWalk
