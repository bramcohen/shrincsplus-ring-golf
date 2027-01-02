import Alias29RingBody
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

abbrev selectBody.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r4 := (.bin .add (.bin .sll (.reg .x22) (.c 14#64)) (.reg .x27)) }, [], []⟩, (.ite .eq (.reg .x31) (.c 0#64) (.c 0x306c#64) (.c 0x3008#64)), .branch, 3, 3⟩
theorem selectBody : (symRun {} (part 91 3) (pc 91) 60) = some selectBody.res := by rfl
abbrev loadSeed.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r6 := (.c 0x2300#64), r13 := (.ld (.c 16#64)), r14 := (.ld (.c 24#64)), r15 := (.c 0#64), r28 := (.bin .add (.reg .x4) (.c 0x2300#64)) }, [], []⟩, (.c 0x3020#64), .endOfCode, 6, 6⟩
theorem loadSeed : (symRun {} (part 94 6) (pc 94) 60) = some loadSeed.res := by rfl
abbrev selectLeft.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .sll (.reg .x22) (.c 1#64))
  ⟨⟨{ RegFile.init with r6 := e0 }, [], []⟩, (.ite .ltu e0 (.reg .x23) (.c 0x3078#64) (.c 0x3074#64)), .branch, 2, 2⟩
theorem selectLeft : (symRun {} (part 119 2) (pc 119) 60) = some selectLeft.res := by rfl
abbrev modLeft.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r6 := (.bin .sub (.reg .x6) (.reg .x23)) }, [], []⟩, (.c 0x3078#64), .endOfCode, 1, 1⟩
theorem modLeft : (symRun {} (part 121 1) (pc 121) 60) = some modLeft.res := by rfl
abbrev selectRight.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x6) (.c 1#64))
  ⟨⟨{ RegFile.init with r7 := e0 }, [], []⟩, (.ite .ltu e0 (.reg .x23) (.c 0x3084#64) (.c 0x3080#64)), .branch, 2, 2⟩
theorem selectRight : (symRun {} (part 122 2) (pc 122) 60) = some selectRight.res := by rfl
abbrev modRight.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r7 := (.bin .sub (.reg .x7) (.reg .x23)) }, [], []⟩, (.c 0x3084#64), .endOfCode, 1, 1⟩
theorem modRight : (symRun {} (part 124 1) (pc 124) 60) = some modRight.res := by rfl
abbrev loadPair.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .sll (.reg .x6) (.c 5#64))
  let e1 : E := (.bin .add (.reg .x19) e0)
  let e2 : E := (.bin .sll (.reg .x7) (.c 5#64))
  let e3 : E := (.bin .add (.reg .x19) e2)
  ⟨⟨{ RegFile.init with r6 := e1, r7 := e3, r13 := (.ld e1), r14 := (.ld (.bin .add e1 (.c 8#64))), r15 := (.ld (.bin .add e1 (.c 16#64))), r16 := (.ld e3), r17 := (.ld (.bin .add e3 (.c 8#64))), r18 := (.ld (.bin .add e3 (.c 16#64))), r28 := (.bin .add (.reg .x4) (.reg .x24)) }, [], [.valid ⟨(some e3), 16#64⟩ 8, .valid ⟨(some e3), 8#64⟩ 8, .valid ⟨(some e3), 0#64⟩ 8, .valid ⟨(some e1), 16#64⟩ 8, .valid ⟨(some e1), 8#64⟩ 8, .valid ⟨(some e1), 0#64⟩ 8]⟩, (.c 0x30b0#64), .endOfCode, 11, 11⟩
theorem loadPair : (symRun {} (part 125 11) (pc 125) 60) = some loadPair.res := by rfl

def tmp := [Reg.x6,.x7]
theorem norm {z : Nat} {v : Word} (lt : z < 4098) (h : v = BitVec.ofNat 64 z) :
    reduce v = BitVec.ofNat 64 (z%2049) := by
  subst v
  apply BitVec.eq_of_toNat_eq
  unfold reduce
  simp only [BitVec.ult,decide_eq_true_eq,BitVec.toNat_ofNat]
  split
  · rw [BitVec.toNat_ofNat];omega
  · rw [BitVec.toNat_sub,BitVec.toNat_ofNat,BitVec.toNat_ofNat]
    omega

theorem childLeft (s : MachineState) (hp : s.pc = pc 119) (w : s.getReg .x23 = 2049#64) :
    ∃ t j, Steps Sign.image s j j t ∧ j ≤ 3 ∧ t.pc = pc 122 ∧
      t.getReg .x6 = reduce (s.getReg .x22 <<< (1:Nat)) ∧ RegsPreserved [.x6] s t ∧ t.mem = s.mem := by
  have h := run 119 2 selectLeft (by decide) s hp trivial
  have p : (selectLeft.res.toState s).pc = if (s.getReg .x22 <<< (1:Nat)).ult (s.getReg .x23) then pc 122 else pc 121 := rfl
  rw [w] at p
  unfold reduce
  split
  next e =>
    rw [if_pos e] at p
    exact ⟨_,_,h,by decide,p,rfl,SymState.regsPreserved rfl s _,rfl⟩
  next e =>
    rw [if_neg e] at p
    have h' := run 121 1 modLeft (by decide) _ p trivial
    refine ⟨_,_,h.trans h',by decide,rfl,?_,?_,rfl⟩
    · change (s.getReg .x22 <<< (1:Nat)) - s.getReg .x23 = _
      rw [w]
    · intro r hr
      have eq : RegsPreserved [.x6] (selectLeft.res.toState s) (modLeft.res.toState (selectLeft.res.toState s)) :=
        SymState.regsPreserved rfl _ _
      exact (eq r hr).trans ((show RegsPreserved [.x6] s (selectLeft.res.toState s) from SymState.regsPreserved rfl _ _) r hr)

theorem childRight (s : MachineState) (hp : s.pc = pc 122) (w : s.getReg .x23 = 2049#64) :
    ∃ t j, Steps Sign.image s j j t ∧ j ≤ 3 ∧ t.pc = pc 125 ∧
      t.getReg .x7 = reduce (s.getReg .x6 + 1#64) ∧ RegsPreserved [.x7] s t ∧ t.mem = s.mem := by
  have h := run 122 2 selectRight (by decide) s hp trivial
  have p : (selectRight.res.toState s).pc = if (s.getReg .x6 + 1#64).ult (s.getReg .x23) then pc 125 else pc 124 := rfl
  rw [w] at p
  unfold reduce
  split
  next e =>
    rw [if_pos e] at p
    exact ⟨_,_,h,by decide,p,rfl,SymState.regsPreserved rfl s _,rfl⟩
  next e =>
    rw [if_neg e] at p
    have h' := run 124 1 modRight (by decide) _ p trivial
    refine ⟨_,_,h.trans h',by decide,rfl,?_,?_,rfl⟩
    · change (s.getReg .x6 + 1#64) - s.getReg .x23 = _
      rw [w]
    · intro r hr
      have eq : RegsPreserved [.x7] (selectRight.res.toState s) (modRight.res.toState (selectRight.res.toState s)) :=
        SymState.regsPreserved rfl _ _
      exact (eq r hr).trans ((show RegsPreserved [.x7] s (selectRight.res.toState s) from SymState.regsPreserved rfl _ _) r hr)

theorem childPair (s : MachineState) (hp : s.pc = pc 119) (w : s.getReg .x23 = 2049#64)
    {i : Nat} (hi : i < 2049) (c : s.getReg .x22 = BitVec.ofNat 64 i) :
    ∃ t j, Steps Sign.image s j j t ∧ j ≤ 6 ∧ t.pc = pc 125 ∧
      t.getReg .x6 = BitVec.ofNat 64 (2*i%2049) ∧ t.getReg .x7 = BitVec.ofNat 64 ((2*i+1)%2049) ∧
      RegsPreserved tmp s t ∧ t.mem = s.mem := by
  obtain ⟨u,a,h,l,p,r,v,m⟩ := childLeft s hp w
  obtain ⟨t,b,h',l',p',r',v',m'⟩ := childRight u p ((v _ (by decide)).trans w)
  have e : u.getReg .x6 = BitVec.ofNat 64 (2*i%2049) := by
    rw [r,c,Tree.shl_ofNat,pow_one,Nat.mul_comm]
    exact norm (by omega) rfl
  refine ⟨_,_,h.trans h',by omega,p',(v' _ (by decide)).trans e,?_,?_,m'.trans m⟩
  · rw [r',e,bv_ofNat_add,norm (by omega) rfl,show (2*i%2049+1)%2049 = (2*i+1)%2049 by omega]
  · intro z hz
    simp only [tmp,List.mem_cons,List.not_mem_nil,or_false] at hz
    exact (v' z (by simp;tauto)).trans (v z (by simp;tauto))
#print axioms childPair
end Alias29.Images.Ring
