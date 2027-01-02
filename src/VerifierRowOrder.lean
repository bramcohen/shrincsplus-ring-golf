import VerifierRowSetup

/-! Order the owner and sibling labels at PC 7200. For row zero the
signed comparison sees -1 and falls through to the owner root. -/
namespace Alias29.U2752.Verifier.RingSibling
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Forward (part pc run slot slot_nat)
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 1100000

abbrev choose.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.ld (.reg .x8))
  let e1 : E := (.un (.ld .bu 4) e0)
  ⟨⟨{ RegFile.init with r6 := e1, r16 := (.reg .x20), r17 := (.reg .x21), r18 := (.reg .x22) }, [], [.align8 (.reg .x8), .valid ⟨(some (.reg .x8)), 4#64⟩ 1]⟩, (.ite .ne e1 (.c 0#64) (.c 0x1c4c#64) (.c 0x1c34#64)), .branch, 5, 5⟩
theorem choose : (symRun {} (part 176 5) (pc 176) 5) = some choose.res := by rfl
abbrev swap.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r13 := (.reg .x20), r14 := (.reg .x21), r15 := (.reg .x22), r16 := (.reg .x13), r17 := (.reg .x14), r18 := (.reg .x15) }, [], []⟩, (.c 0x1c4c#64), .fuel, 6, 6⟩
theorem swap : (symRun {} (part 181 6) (pc 181) 6) = some swap.res := by rfl
abbrev back.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x9) (.c 0xffffffffffffffff#64))
  ⟨⟨{ RegFile.init with r8 := (.bin .add (.reg .x8) (.c 0xfffffffffffffff8#64)), r9 := e0, r19 := (.bin .add (.reg .x19) (.c 0xffffffffffffffe0#64)) }, [], []⟩, (.ite .ge e0 (.c 0#64) (.c 0x1a64#64) (.c 0x1c5c#64)), .branch, 4, 4⟩
theorem back : (symRun {} (part 187 4) (pc 187) 4) = some back.res := by rfl

def orderCost (w : Word) := if direction w = 0 then 15 else 9
def rightLabel (w : Word) (owner sib : Label) := if direction w = 0 then sib else owner
def leftLabel (w : Word) (owner sib : Label) := if direction w = 0 then owner else sib
def exitPC (i : Nat) : Word := if i = 0 then 7260 else 6756

structure Next (t : MachineState) (i : Nat) : Prop where
  pc : t.pc = exitPC i
  row : t.getReg .x8 = BitVec.ofNat 64 (5176+8*i)
  index : t.getReg .x9 = BitVec.ofNat 64 i - 1
  sibling : t.getReg .x19 = BitVec.ofNat 64 (8192+32*i)

variable {s t u : MachineState} {i : Nat}

theorem Next.pair (a : Next t (i+1)) : t.pc = 6756 ∧ Pointers t i := by
  refine ⟨a.pc,?_,?_,a.sibling⟩
  · rw [a.row,slot,show 5176+8*(i+1) = 5184+8*i by omega]
  · rw [a.index, BitVec.ofNat_add]
    exact add_sub_cancel_right _ _

private theorem test : ∀ j : Fin 46,
    (if !(BitVec.slt (BitVec.ofNat 64 j.val + 18446744073709551615#64) 0#64)
      then 6756#64 else 7260#64) = exitPC j.val := by decide +kernel

def changed := [Reg.x6,.x13,.x14,.x15,.x16,.x17,.x18]

private theorem access : ∀ j : Fin 46, (slot j.val).toNat % 8 = 0 ∧
    accessValid (slot j.val + 4) 1 = true := by decide +kernel

private theorem place (hp : s.pc = 7200) (p : Pointers s i) (hi : i < 46) :
    let w := s.getMem (slot i)
    ∃ t j, Steps image s j j t ∧ j+4 = orderCost w ∧ t.pc = 7244 ∧
      peer t = rightLabel w (saved s) (node s) ∧ node t = leftLabel w (saved s) (node s) ∧
      RegsPreserved changed s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have ok : choose.res.obligs s := by
    simp only [Result.obligs, choose.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
      p.row]
    exact access ⟨i,hi⟩
  have st := run 176 5 choose (by decide) s hp ok
  have atEnd : (choose.res.toState s).pc =
      if direction (s.getMem (slot i)) = 0 then 7220 else 7244 := by
    simp only [Result.toState_pc,choose.res,E.eval,CmpOp.eval,
      bne_iff_ne,ne_eq,ite_not,p.row]
    change (if (direction (s.getMem (slot i))).zeroExtend 64 = 0 then 7220 else 7244) = _
    have dz (d : BitVec 8) : d.zeroExtend 64 = 0 ↔ d = 0 := by
      simp [← BitVec.toNat_inj,BitVec.zeroExtend]
      have := d.isLt
      omega
    simp only [dz]
  dsimp only
  by_cases zero : direction (s.getMem (slot i)) = 0
  · rw [if_pos zero] at atEnd
    have sw := run 181 6 swap (by decide) _ atEnd trivial
    rw [orderCost,rightLabel,leftLabel,if_pos zero,if_pos zero,if_pos zero]
    refine ⟨_,_,st.trans sw,rfl,rfl,rfl,rfl,?_,fun _ => rfl⟩
    intro r hr
    cases r <;> first | exact absurd (by decide) hr | rfl
  · rw [if_neg zero] at atEnd
    rw [orderCost,rightLabel,leftLabel,if_neg zero,if_neg zero,if_neg zero]
    exact ⟨_,_,st,rfl,atEnd,rfl,rfl,SymState.regsPreserved rfl s _,fun _ => rfl⟩

def orderRegs := [Reg.x6,.x8,.x9,.x13,.x14,.x15,.x16,.x17,.x18,.x19]

/-- Direction byte zero leaves the owner in x13..x15, with the sibling
in x16..x18. A nonzero byte places the labels in the opposite order. -/
theorem order (hp : s.pc = 7200) (p : Pointers s i) (hi : i < 46) :
    let w := s.getMem (slot i)
    ∃ u, Steps image s (orderCost w) (orderCost w) u ∧ Next u i ∧
      peer u = rightLabel w (saved s) (node s) ∧ node u = leftLabel w (saved s) (node s) ∧
      RegsPreserved orderRegs s u ∧ ∀ a, u.getMem a = s.getMem a := by
  obtain ⟨t,j,st,c,pt,l,r,keep,f⟩ := place hp p hi
  have e := run 187 4 back (by decide) t pt trivial
  have x := (keep .x9 (by decide)).trans p.index
  have y := (keep .x8 (by decide)).trans p.row
  have z := (keep .x19 (by decide)).trans p.sibling
  dsimp only
  rw [← c]
  refine ⟨_,st.trans e,⟨?_,?_,?_,?_⟩,l,r,?_,f⟩
  · simp only [Result.toState_pc,back.res,E.eval,BinOp.eval,CmpOp.eval,x]
    exact test ⟨i,hi⟩
  · change t.getReg .x8 + 18446744073709551608#64 = _
    rw [y,slot,show 5184+8*i=5176+8*i+8 by omega,BitVec.ofNat_add (x:=5176+8*i),
      BitVec.add_assoc,show BitVec.ofNat 64 8 + 18446744073709551608#64 = 0#64 from rfl,BitVec.add_zero]
  · change t.getReg .x9 + 18446744073709551615#64 = _
    rw [x,sub_eq_add_neg];rfl
  · change t.getReg .x19 + 18446744073709551584#64 = _
    rw [z,address,show 8192+32*(i+1)=8192+32*i+32 by omega,BitVec.ofNat_add (x:=8192+32*i),
      BitVec.add_assoc,show BitVec.ofNat 64 32 + 18446744073709551584#64 = 0#64 from rfl,BitVec.add_zero]
  · exact keep.trans (SymState.regsPreserved (clob := [.x8,.x9,.x19]) rfl t _)
      (by simp [changed,orderRegs]) (by simp [orderRegs])

#print axioms order
#print axioms Next.pair
end Alias29.U2752.Verifier.RingSibling
