import SymIrAbbrev2752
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

abbrev seed.res : Result :=
  let e0 := (.ld (eC 24))
  let e1 := (bR e0 (eC 1))
  let e2 := (bO e1 (eC 0))
  let e3 := (.ld (eC 16))
  let e4 := (bA (eR .x4) (eC 0x2300))
  ⟨⟨{ RegFile.init with r6 := e2, r7 := (eC 0), r13 := e3, r14 := e0, r15 := (eC 0), r28 := e4 }, [((mA .x10 56), e2), ((mA .x10 48), (bO (bR e3 (eC 1)) (bL e0 (eC 63)))), ((mA .x10 40), (bL e3 (eC 63))), ((mA .x10 32), (eC 0)), ((mA .x10 24), (eC 0)), ((mA .x10 8), e4)], [.valid (mA .x10 56) 8, .valid (mA .x10 48) 8, .valid (mA .x10 40) 8, .valid (mA .x10 32) 8, .valid (mA .x10 24) 8, .valid (mA .x10 8) 8]⟩, (eC 0x6b54), .ecall, 19, 19⟩
theorem seed : (symRun {} (part 94 20) (pc 94) 20) = some seed.res := by rfl
abbrev pair.res : Result :=
  let e0 := (bR (eR .x14) (eC 1))
  let e1 := (bL (eR .x15) (eC 63))
  let e2 := (bO e0 e1)
  ⟨⟨{ RegFile.init with r6 := e2, r7 := e1 }, [((mA .x10 56), e2), ((mA .x10 48), (bO (bR (eR .x13) (eC 1)) (bL (eR .x14) (eC 63)))), ((mA .x10 40), (bO (bO (bR (eR .x17) (eC 2)) (bL (eR .x18) (eC 62))) (bL (eR .x13) (eC 63)))), ((mA .x10 32), (bO (bR (eR .x16) (eC 2)) (bL (eR .x17) (eC 62)))), ((mA .x10 24), (bL (eR .x16) (eC 62))), ((mA .x10 8), (eR .x28))], [.valid (mA .x10 56) 8, .valid (mA .x10 48) 8, .valid (mA .x10 40) 8, .valid (mA .x10 32) 8, .valid (mA .x10 24) 8, .valid (mA .x10 8) 8]⟩, (eC 0x6c04), .ecall, 21, 21⟩
theorem pair : (symRun {} (part 136 22) (pc 136) 22) = some pair.res := by rfl
abbrev link.res : Result :=
  let e0 := (bR (eR .x14) (eC 1))
  let e1 := (bL (eR .x15) (eC 63))
  let e2 := (bO e0 e1)
  let e3 := (bA (eR .x28) (eC 0xffffffffffffff00))
  ⟨⟨{ RegFile.init with r6 := e2, r7 := e1, r28 := e3 }, [((mA .x10 56), e2), ((mA .x10 48), (bO (bR (eR .x13) (eC 1)) (bL (eR .x14) (eC 63)))), ((mA .x10 40), (bL (eR .x13) (eC 63))), ((mA .x10 32), (eC 0)), ((mA .x10 24), (eC 0)), ((mA .x10 8), e3)], [.valid (mA .x10 56) 8, .valid (mA .x10 48) 8, .valid (mA .x10 40) 8, .valid (mA .x10 32) 8, .valid (mA .x10 24) 8, .valid (mA .x10 8) 8]⟩, (eC 0x6c68), .ecall, 14, 14⟩
theorem link : (symRun {} (part 168 15) (pc 168) 15) = some link.res := by rfl
abbrev readSeed.res : Result :=
  ⟨⟨{ RegFile.init with r3 := (eC 135), r13 := (.ld (eR .x12)), r14 := (.ld (bA (eR .x12) (eC 8))), r15 := (eC 0) }, [], [.valid (mA .x12 8) 8, .valid (mA .x12 0) 8]⟩, (eC 0x6c94), .jump, 5, 5⟩
theorem readSeed : (symRun {} (part 114 5) (pc 114) 5) = some readSeed.res := by rfl
abbrev readPair.res : Result :=
  let e0 := (bA (eR .x12) (eC 16))
  let e1 := (.ld e0)
  let e2 := (.bin .remu e1 (eR .x3))
  let e3 := (bL e2 (eC 57))
  ⟨⟨{ RegFile.init with r6 := e2, r7 := e3, r13 := (.ld (eR .x12)), r14 := (bO (bR (bL (.ld (bA (eR .x12) (eC 8))) (eC 7)) (eC 7)) e3), r15 := (bR e2 (eC 7)) }, [], [.valid (mA .x12 16) 8, .valid (mA .x12 8) 8, .valid (mA .x12 0) 8]⟩, (eC 0x6c94), .jump, 10, 13⟩
theorem readPair : (symRun {} (part 158 10) (pc 158) 10) = some readPair.res := by rfl
abbrev readLink.res : Result :=
  let e0 := (bA (eR .x12) (eC 16))
  let e1 := (.ld e0)
  let e2 := (.bin .remu e1 (eR .x3))
  let e3 := (bL e2 (eC 57))
  ⟨⟨{ RegFile.init with r3 := (eC 131), r6 := e2, r7 := e3, r13 := (.ld (eR .x12)), r14 := (bO (bR (bL (.ld (bA (eR .x12) (eC 8))) (eC 7)) (eC 7)) e3), r15 := (bR e2 (eC 7)) }, [], [.valid (mA .x12 16) 8, .valid (mA .x12 8) 8, .valid (mA .x12 0) 8]⟩, (eC 0x6c94), .fuel, 10, 13⟩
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
