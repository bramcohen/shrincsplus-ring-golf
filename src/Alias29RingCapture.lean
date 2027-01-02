import Alias29RingHash
namespace Alias29.Images.Ring
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option maxHeartbeats 210000
set_option maxRecDepth 4200
open FieldTree ShrincsGolfCandidate.S2795.Wire
open Dp (MemEqOutside)
set_option linter.unusedSimpArgs false
open ShrincsGolfCandidate.S2795.Scheme

abbrev checkSib.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨RegFile.init, [], []⟩, (.ite .ne (.reg .x28) (.reg .x29) (.c 0x31a4#64) (.c 0x3198#64)), .branch, 1, 1⟩
theorem checkSib : (symRun {} (part 193 1) (pc 193) 60) = some checkSib.res := by rfl
abbrev setSib.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨RegFile.init, [(⟨(some (.reg .x30)), 16#64⟩, (.reg .x15)), (⟨(some (.reg .x30)), 8#64⟩, (.reg .x14)), (⟨(some (.reg .x30)), 0#64⟩, (.reg .x13))], [.valid ⟨(some (.reg .x30)), 16#64⟩ 8, .valid ⟨(some (.reg .x30)), 8#64⟩ 8, .valid ⟨(some (.reg .x30)), 0#64⟩ 8]⟩, (.c 0x31a4#64), .endOfCode, 3, 3⟩
theorem setSib : (symRun {} (part 194 3) (pc 194) 60) = some setSib.res := by rfl
abbrev checkGuard.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨RegFile.init, [], []⟩, (.ite .ne (.reg .x28) (.reg .x31) (.c 0x31b8#64) (.c 0x31a8#64)), .branch, 1, 1⟩
theorem checkGuard : (symRun {} (part 197 1) (pc 197) 60) = some checkGuard.res := by rfl
abbrev setGuard.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r6 := (.c 0x2000#64) }, [(⟨none, 0x2010#64⟩, (.reg .x15)), (⟨none, 0x2008#64⟩, (.reg .x14)), (⟨none, 0x2000#64⟩, (.reg .x13))], []⟩, (.c 0x31b8#64), .endOfCode, 4, 4⟩
theorem setGuard : (symRun {} (part 198 4) (pc 198) 60) = some setGuard.res := by rfl
abbrev loopCond.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨RegFile.init, [], []⟩, (.ite .ltu (.reg .x4) (.reg .x28) (.c 0x3130#64) (.c 0x31bc#64)), .branch, 1, 1⟩
theorem loopCond : (symRun {} (part 202 1) (pc 202) 60) = some loopCond.res := by rfl
abbrev advance.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r28 := (.bin .add (.reg .x28) (.c 0xffffffffffffff00#64)) }, [], []⟩, (.c 0x3134#64), .endOfCode, 1, 1⟩
theorem advance : (symRun {} (part 168 1) (pc 168) 60) = some advance.res := by rfl
abbrev commit.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x22) (.c 1#64))
  ⟨⟨{ RegFile.init with r20 := (.bin .add (.reg .x20) (.c 32#64)), r22 := e0 }, [(⟨(some (.reg .x20)), 16#64⟩, (.reg .x15)), (⟨(some (.reg .x20)), 8#64⟩, (.reg .x14)), (⟨(some (.reg .x20)), 0#64⟩, (.reg .x13))], [.valid ⟨(some (.reg .x20)), 16#64⟩ 8, .valid ⟨(some (.reg .x20)), 8#64⟩ 8, .valid ⟨(some (.reg .x20)), 0#64⟩ 8]⟩, (.ite .ltu e0 (.reg .x21) (.c 0x2ffc#64) (.c 0x31d4#64)), .branch, 6, 6⟩
theorem commit : (symRun {} (part 203 6) (pc 203) 60) = some commit.res := by rfl

def Valid (a : Nat) := a % 8 = 0 ∧ a + 24 ≤ 2^24
def AtNode (s : MachineState) (a : Nat) (x : Node) := NodeAt s (BitVec.ofNat 64 a) x
def Written (s t : MachineState) (a : Nat) (p : Prop) (x : Node) :=
  (p → AtNode t a x) ∧
  (∀ z : Word, (p → z.toNat < a ∨ a+24 ≤ z.toNat) → t.getMem z = s.getMem z)
theorem notWritten {p : Prop} (h : ¬p) (s : MachineState) (a : Nat) (x : Node) :
    Written s s a p x := ⟨fun f => False.elim (h f),fun _ _ => rfl⟩

theorem valueWrite {s t : MachineState} {a : Nat} {x : Node} {p : Prop} (h : p) (v : Valid a)
    (w : ∀ z, t.getMem z =
      if z = BitVec.ofNat 64 (a+16) then hi x else
      if z = BitVec.ofNat 64 (a+8) then nodeLo1 x else
      if z = BitVec.ofNat 64 a then nodeLo0 x else s.getMem z) :
    Written s t a p x := by
  have l := v.2
  have d1 : BitVec.ofNat 64 a ≠ BitVec.ofNat 64 (a+16) := Pre.ofNat_ne (by omega) (by omega) (by omega)
  have d2 : BitVec.ofNat 64 a ≠ BitVec.ofNat 64 (a+8) := Pre.ofNat_ne (by omega) (by omega) (by omega)
  have d3 : BitVec.ofNat 64 (a+8) ≠ BitVec.ofNat 64 (a+16) := Pre.ofNat_ne (by omega) (by omega) (by omega)
  constructor
  · intro _
    unfold AtNode NodeAt
    rw [w,if_neg d1,if_neg d2,if_pos rfl,bv_ofNat_add,bv_ofNat_add]
    rw [w,if_neg d3,if_pos rfl,w,if_pos rfl]
    exact ⟨rfl,rfl,rfl⟩
  · intro z hz
    have hz' := hz h
    have miss (i : Nat) (l : a ≤ i) (u : i < a+24) : z ≠ BitVec.ofNat 64 i := by
      rintro rfl
      rw [bv_ofNat_toNat_of_lt (by omega)] at hz'
      omega
    rw [w,if_neg (miss _ (by omega) (by omega)),if_neg (miss _ (by omega) (by omega)),if_neg (miss _ (by omega) (by omega))]

variable {s : MachineState} {a : Nat} {x : Node}

theorem sibling (hp : s.pc = pc 193) (w : s.getReg .x30 = BitVec.ofNat 64 a)
    (v : Valid a) (d : NodeRegs s .x13 .x14 .x15 x) :
    ∃ t j, Steps Sign.image s j j t ∧ j ≤ 4 ∧ t.pc = pc 197 ∧
      RegsPreserved [] s t ∧ Written s t a (s.getReg .x28 = s.getReg .x29) x := by
  have e := run 193 1 checkSib (by decide) s hp trivial
  have p : (checkSib.res.toState s).pc = if !(s.getReg .x28 == s.getReg .x29) then pc 197 else pc 194 := rfl
  by_cases b : s.getReg .x28 = s.getReg .x29
  · rw [if_neg (by simp [b])] at p
    have f := run 194 3 setSib (by decide) _ p (by
      have ww : (checkSib.res.toState s).getReg .x30 = BitVec.ofNat 64 a := w
      obtain ⟨i,j⟩ := v
      simp only [Result.toState_getMem, Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, Result.toState_getReg, RegFile.get, memEval, setSib.res, and_true, true_and]
      simp only [checkSib.res,E.eval,w,bv_ofNat_add,BitVec.add_zero]
      exact ⟨Pre.accN0 (by omega) (by omega),Pre.accN0 (by omega) (by omega),Pre.accN0 (by omega) (by omega)⟩)
    refine ⟨_,_,e.trans f,by decide,rfl,?_,valueWrite b v ?_⟩
    · intro r _
      cases r <;> rfl
    · intro z
      obtain ⟨aa,bb,cc⟩ := d
      simp only [Result.toState_getMem,setSib.res,memEval,Addr.eval,E.eval,
        Result.toState_getReg,checkSib.res,RegFile.get,w,bv_ofNat_add,aa,bb,cc,BitVec.add_zero]
      rfl
  · rw [if_pos (by simp [b])] at p
    refine ⟨_,_,e,by decide,p,SymState.regsPreserved rfl s _,?_⟩
    exact ⟨fun f => False.elim (b f),fun _ _ => rfl⟩
theorem guardStore (hp : s.pc = pc 197) (d : NodeRegs s .x13 .x14 .x15 x) :
    ∃ t j, Steps Sign.image s j j t ∧ j ≤ 5 ∧ t.pc = pc 202 ∧
      RegsPreserved [.x6] s t ∧ Written s t 8192 (s.getReg .x28 = s.getReg .x31) x := by
  have e := run 197 1 checkGuard (by decide) s hp trivial
  have p : (checkGuard.res.toState s).pc = if !(s.getReg .x28 == s.getReg .x31) then pc 202 else pc 198 := rfl
  by_cases b : s.getReg .x28 = s.getReg .x31
  · rw [if_neg (by simp [b])] at p
    have f := run 198 4 setGuard (by decide) _ p (by simp [Result.obligs,setGuard.res,Oblig.all])
    refine ⟨_,_,e.trans f,by decide,rfl,?_,valueWrite b (by unfold Valid;decide) ?_⟩
    · intro r h
      cases r <;> first | exact False.elim (h (by decide)) | rfl
    · intro z
      obtain ⟨aa,bb,cc⟩ := d
      simp only [Result.toState_getMem,setGuard.res,memEval,Addr.eval,E.eval,
        Result.toState_getReg,checkGuard.res,RegFile.get,aa,bb,cc]
      rfl
  · rw [if_pos (by simp [b])] at p
    refine ⟨_,_,e,by decide,p,SymState.regsPreserved rfl s _,?_⟩
    exact ⟨fun f => False.elim (b f),fun _ _ => rfl⟩
#print axioms sibling
#print axioms guardStore
end Alias29.Images.Ring
