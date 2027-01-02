import SignRingRun2752

/-! The seed, binary and unary HASH sites. In each case verify both
the write sequence and the actual answer-consuming instructions. -/
namespace Alias29.U2752.Signer.Scan.RingRows
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 7000
set_option maxHeartbeats 1100000

variable {s t : MachineState}

abbrev seed.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.ld (.c 24#64))
  let e1 : E := (.bin .srl e0 (.c 1#64))
  let e2 : E := (.bin .or e1 (.c 0#64))
  let e3 : E := (.ld (.c 16#64))
  let e4 : E := (.bin .add (.reg .x4) (.c 0x2300#64))
  ⟨⟨{ RegFile.init with r6 := e2, r7 := (.c 0#64), r13 := e3, r14 := e0, r15 := (.c 0#64), r28 := e4 }, [(⟨(some (.reg .x10)), 56#64⟩, e2), (⟨(some (.reg .x10)), 48#64⟩, (.bin .or (.bin .srl e3 (.c 1#64)) (.bin .sll e0 (.c 63#64)))), (⟨(some (.reg .x10)), 40#64⟩, (.bin .sll e3 (.c 63#64))), (⟨(some (.reg .x10)), 32#64⟩, (.c 0#64)), (⟨(some (.reg .x10)), 24#64⟩, (.c 0#64)), (⟨(some (.reg .x10)), 8#64⟩, e4)], [.valid ⟨(some (.reg .x10)), 56#64⟩ 8, .valid ⟨(some (.reg .x10)), 48#64⟩ 8, .valid ⟨(some (.reg .x10)), 40#64⟩ 8, .valid ⟨(some (.reg .x10)), 32#64⟩ 8, .valid ⟨(some (.reg .x10)), 24#64⟩ 8, .valid ⟨(some (.reg .x10)), 8#64⟩ 8]⟩, (.c 0x6b54#64), .ecall, 19, 19⟩
theorem seed : (symRun {} (part 94 20) (pc 94) 20) = some seed.res := by rfl
abbrev pair.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .srl (.reg .x14) (.c 1#64))
  let e1 : E := (.bin .sll (.reg .x15) (.c 63#64))
  let e2 : E := (.bin .or e0 e1)
  ⟨⟨{ RegFile.init with r6 := e2, r7 := e1 }, [(⟨(some (.reg .x10)), 56#64⟩, e2), (⟨(some (.reg .x10)), 48#64⟩, (.bin .or (.bin .srl (.reg .x13) (.c 1#64)) (.bin .sll (.reg .x14) (.c 63#64)))), (⟨(some (.reg .x10)), 40#64⟩, (.bin .or (.bin .or (.bin .srl (.reg .x17) (.c 2#64)) (.bin .sll (.reg .x18) (.c 62#64))) (.bin .sll (.reg .x13) (.c 63#64)))), (⟨(some (.reg .x10)), 32#64⟩, (.bin .or (.bin .srl (.reg .x16) (.c 2#64)) (.bin .sll (.reg .x17) (.c 62#64)))), (⟨(some (.reg .x10)), 24#64⟩, (.bin .sll (.reg .x16) (.c 62#64))), (⟨(some (.reg .x10)), 8#64⟩, (.reg .x28))], [.valid ⟨(some (.reg .x10)), 56#64⟩ 8, .valid ⟨(some (.reg .x10)), 48#64⟩ 8, .valid ⟨(some (.reg .x10)), 40#64⟩ 8, .valid ⟨(some (.reg .x10)), 32#64⟩ 8, .valid ⟨(some (.reg .x10)), 24#64⟩ 8, .valid ⟨(some (.reg .x10)), 8#64⟩ 8]⟩, (.c 0x6c04#64), .ecall, 21, 21⟩
theorem pair : (symRun {} (part 136 22) (pc 136) 22) = some pair.res := by rfl
abbrev link.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .srl (.reg .x14) (.c 1#64))
  let e1 : E := (.bin .sll (.reg .x15) (.c 63#64))
  let e2 : E := (.bin .or e0 e1)
  let e3 : E := (.bin .add (.reg .x28) (.c 0xffffffffffffff00#64))
  ⟨⟨{ RegFile.init with r6 := e2, r7 := e1, r28 := e3 }, [(⟨(some (.reg .x10)), 56#64⟩, e2), (⟨(some (.reg .x10)), 48#64⟩, (.bin .or (.bin .srl (.reg .x13) (.c 1#64)) (.bin .sll (.reg .x14) (.c 63#64)))), (⟨(some (.reg .x10)), 40#64⟩, (.bin .sll (.reg .x13) (.c 63#64))), (⟨(some (.reg .x10)), 32#64⟩, (.c 0#64)), (⟨(some (.reg .x10)), 24#64⟩, (.c 0#64)), (⟨(some (.reg .x10)), 8#64⟩, e3)], [.valid ⟨(some (.reg .x10)), 56#64⟩ 8, .valid ⟨(some (.reg .x10)), 48#64⟩ 8, .valid ⟨(some (.reg .x10)), 40#64⟩ 8, .valid ⟨(some (.reg .x10)), 32#64⟩ 8, .valid ⟨(some (.reg .x10)), 24#64⟩ 8, .valid ⟨(some (.reg .x10)), 8#64⟩ 8]⟩, (.c 0x6c68#64), .ecall, 14, 14⟩
theorem link : (symRun {} (part 168 15) (pc 168) 15) = some link.res := by rfl
abbrev readSeed.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r3 := (.c 135#64), r13 := (.ld (.reg .x12)), r14 := (.ld (.bin .add (.reg .x12) (.c 8#64))), r15 := (.c 0#64) }, [], [.valid ⟨(some (.reg .x12)), 8#64⟩ 8, .valid ⟨(some (.reg .x12)), 0#64⟩ 8]⟩, (.c 0x6c94#64), .jump, 5, 5⟩
theorem readSeed : (symRun {} (part 114 5) (pc 114) 5) = some readSeed.res := by rfl
abbrev readPair.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x12) (.c 16#64))
  let e1 : E := (.ld e0)
  let e2 : E := (.bin .remu e1 (.reg .x3))
  let e3 : E := (.bin .sll e2 (.c 57#64))
  ⟨⟨{ RegFile.init with r6 := e2, r7 := e3, r13 := (.ld (.reg .x12)), r14 := (.bin .or (.bin .srl (.bin .sll (.ld (.bin .add (.reg .x12) (.c 8#64))) (.c 7#64)) (.c 7#64)) e3), r15 := (.bin .srl e2 (.c 7#64)) }, [], [.valid ⟨(some (.reg .x12)), 16#64⟩ 8, .valid ⟨(some (.reg .x12)), 8#64⟩ 8, .valid ⟨(some (.reg .x12)), 0#64⟩ 8]⟩, (.c 0x6c94#64), .jump, 10, 13⟩
theorem readPair : (symRun {} (part 158 10) (pc 158) 10) = some readPair.res := by rfl
abbrev readLink.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x12) (.c 16#64))
  let e1 : E := (.ld e0)
  let e2 : E := (.bin .remu e1 (.reg .x3))
  let e3 : E := (.bin .sll e2 (.c 57#64))
  ⟨⟨{ RegFile.init with r3 := (.c 131#64), r6 := e2, r7 := e3, r13 := (.ld (.reg .x12)), r14 := (.bin .or (.bin .srl (.bin .sll (.ld (.bin .add (.reg .x12) (.c 8#64))) (.c 7#64)) (.c 7#64)) e3), r15 := (.bin .srl e2 (.c 7#64)) }, [], [.valid ⟨(some (.reg .x12)), 16#64⟩ 8, .valid ⟨(some (.reg .x12)), 8#64⟩ 8, .valid ⟨(some (.reg .x12)), 0#64⟩ 8]⟩, (.c 0x6c94#64), .fuel, 10, 13⟩
theorem readLink : (symRun {} (part 183 10) (pc 183) 10) = some readLink.res := by rfl

structure Called (s t : MachineState) (serial : Word) : Prop extends Hold s t where
  next : t.pc = pc 193
  base : t.getReg .x4 = s.getReg .x4
  tag : t.getReg .x28 = serial

theorem seed_call (hp : s.pc = pc 94) (p : Port s) (h : Hash) :
    ∃ t, Run h s t 1 ∧ Called s t (s.getReg .x4 + w (256*35)) := by
  have ok : seed.res.obligs s := by
    simp only [Result.obligs,seed.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,p.input]
    decide
  let q := seed.res.toState s
  have pq : Port q := ⟨p.mode,p.input,p.len,p.output⟩
  have a := symRun_sound seed (here 94 20 (by decide)) s hp ok
  have b := call (symRun_ecall seed (here 94 20 (by decide)) s ok rfl) pq h
  have e : (answer h q).getReg .x12 = 4160 := p.output
  have c := symRun_sound readSeed (here 114 5 (by decide)) (answer h q) rfl (by
    simp only [Result.obligs,readSeed.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,e]
    decide)
  have f : Frame s q := by
    intro z hz
    apply memEval_frame
    simp only [seed.res,List.mem_cons,List.not_mem_nil,or_false]
    rintro x (rfl|rfl|rfl|rfl|rfl|rfl) <;> rintro rfl <;>
      simp only [Addr.eval,E.eval,p.input] at hz <;> exact absurd hz (by decide)
  refine ⟨_, ((Run.steps a).trans b).trans (.steps c), ⟨?_, f.trans (answer_frame pq h)⟩,rfl,rfl,rfl⟩
  intro r hr
  cases r <;> first | exact absurd hr (by decide) | rfl

theorem pair_call (hp : s.pc = pc 136) (p : Port s) (h : Hash) :
    ∃ t, Run h s t 1 ∧ Called s t (s.getReg .x28) := by
  have ok : pair.res.obligs s := by
    simp only [Result.obligs,pair.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,p.input]
    decide
  let q := pair.res.toState s
  have pq : Port q := ⟨p.mode,p.input,p.len,p.output⟩
  have a := symRun_sound pair (here 136 22 (by decide)) s hp ok
  have b := call (symRun_ecall pair (here 136 22 (by decide)) s ok rfl) pq h
  have e : (answer h q).getReg .x12 = 4160 := p.output
  have c := symRun_sound readPair (here 158 10 (by decide)) (answer h q) rfl (by
    simp only [Result.obligs,readPair.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,e]
    decide)
  have f : Frame s q := by
    intro z hz
    apply memEval_frame
    simp only [pair.res,List.mem_cons,List.not_mem_nil,or_false]
    rintro x (rfl|rfl|rfl|rfl|rfl|rfl) <;> rintro rfl <;>
      simp only [Addr.eval,E.eval,p.input] at hz <;> exact absurd hz (by decide)
  refine ⟨_, ((Run.steps a).trans b).trans (.steps c), ⟨?_, f.trans (answer_frame pq h)⟩,rfl,rfl,rfl⟩
  intro r hr
  cases r <;> first | exact absurd hr (by decide) | rfl

theorem link_call (hp : s.pc = pc 168) (p : Port s) (h : Hash) :
    ∃ t, Run h s t 1 ∧ Called s t (s.getReg .x28 - 256) := by
  have ok : link.res.obligs s := by
    simp only [Result.obligs,link.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,p.input]
    decide
  let q := link.res.toState s
  have pq : Port q := ⟨p.mode,p.input,p.len,p.output⟩
  have a := symRun_sound link (here 168 15 (by decide)) s hp ok
  have b := call (symRun_ecall link (here 168 15 (by decide)) s ok rfl) pq h
  have e : (answer h q).getReg .x12 = 4160 := p.output
  have c := symRun_sound readLink (here 183 10 (by decide)) (answer h q) rfl (by
    simp only [Result.obligs,readLink.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,e]
    decide)
  have f : Frame s q := by
    intro z hz
    apply memEval_frame
    simp only [link.res,List.mem_cons,List.not_mem_nil,or_false]
    rintro x (rfl|rfl|rfl|rfl|rfl|rfl) <;> rintro rfl <;>
      simp only [Addr.eval,E.eval,p.input] at hz <;> exact absurd hz (by decide)
  refine ⟨_, ((Run.steps a).trans b).trans (.steps c), ⟨?_, f.trans (answer_frame pq h)⟩,rfl,rfl,?_⟩
  · intro r hr
    cases r <;> first | exact absurd hr (by decide) | rfl
  · rw [BitVec.sub_eq_add_neg]; rfl

#print axioms seed_call
#print axioms pair_call
#print axioms link_call
end Alias29.U2752.Signer.Scan.RingRows
