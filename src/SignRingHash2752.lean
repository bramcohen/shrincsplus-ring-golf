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

abbrev seed.res : Result := eval% ((symRun {} (part 94 20) (pc 94) 20).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem seed : (symRun {} (part 94 20) (pc 94) 20) = some seed.res := Eq.refl (some seed.res)
#print axioms seed
abbrev pair.res : Result := eval% ((symRun {} (part 136 22) (pc 136) 22).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem pair : (symRun {} (part 136 22) (pc 136) 22) = some pair.res := Eq.refl (some pair.res)
#print axioms pair
abbrev link.res : Result := eval% ((symRun {} (part 168 15) (pc 168) 15).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem link : (symRun {} (part 168 15) (pc 168) 15) = some link.res := Eq.refl (some link.res)
#print axioms link
abbrev readSeed.res : Result := eval% ((symRun {} (part 114 5) (pc 114) 5).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem readSeed : (symRun {} (part 114 5) (pc 114) 5) = some readSeed.res := Eq.refl (some readSeed.res)
#print axioms readSeed
abbrev readPair.res : Result := eval% ((symRun {} (part 158 10) (pc 158) 10).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem readPair : (symRun {} (part 158 10) (pc 158) 10) = some readPair.res := Eq.refl (some readPair.res)
#print axioms readPair
abbrev readLink.res : Result := eval% ((symRun {} (part 183 10) (pc 183) 10).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem readLink : (symRun {} (part 183 10) (pc 183) 10) = some readLink.res := Eq.refl (some readLink.res)
#print axioms readLink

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
