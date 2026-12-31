import SignLogRingCharge2752

/-! Exact charges for the three row HASH sites, using the existing
symbolic blocks from SignRingHash2752. See SignLogRingComparison2752.md. -/
namespace Alias29.U2752.Signer.Scan.RingRows.LogCharge
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.SignerLog.Scan.TargetStages.RowWindow (Charge window)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

variable {s t : MachineState}

def OffPacket (s t : MachineState) : Prop :=
  ∀ a : Word, 4192 ≤ a.toNat → t.getMem a = s.getMem a

theorem off_answer (p : Port s) (h : Hash) : OffPacket s (answer h s) := by
  intro a ha
  rw [answer,writeHash,p.output]
  simp only [MachineState.getMem_setPC,MachineState.writeWords]
  iterate 4 rw [MachineState.getMem_setMem_ne (by rintro rfl; exact absurd ha (by decide))]

theorem seed_exact (hp : s.pc = pc 94) (p : Port s) (h : Hash) :
    let t := readSeed.res.toState (answer h (seed.res.toState s))
    Charge h s t 1 24 ∧ Called s t (s.getReg .x4 + w (256*35)) ∧ OffPacket s t := by
  dsimp only
  have ok : seed.res.obligs s := by
    simp only [Result.obligs,seed.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,p.input]
    decide
  let q := seed.res.toState s
  have pq : Port q := ⟨p.mode,p.input,p.len,p.output⟩
  have a := symRun_sound seed (here 94 20 (by decide)) s hp ok
  have b := Charge.hash h (symRun_ecall seed (here 94 20 (by decide)) s ok rfl) pq (by
    change Alias29.U2752.SignerLog.Direct.inside window (pc 113) = true
    decide)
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
  have before := Charge.ordinary (n := 19) (c := 19) h a
    (by rw [hp]; decide) (by rw [hp]; decide) (by decide) le_rfl
  have after := Charge.ordinary (n := 5) (c := 5) h c
    (by change 0x6a8c ≤ (pc 114).toNat; decide)
    (by change (pc 114).toNat ≤ 0x6cf8; decide) (by decide) (by decide)
  refine ⟨(before.trans b).trans after, ⟨⟨?_, f.trans (answer_frame pq h)⟩,rfl,rfl,rfl⟩,?_⟩
  · intro r hr
    cases r <;> first | exact absurd hr (by decide) | rfl
  · intro z hz
    refine (off_answer pq h z hz).trans ?_
    apply memEval_frame
    simp only [seed.res,List.mem_cons,List.not_mem_nil,or_false]
    rintro x (rfl|rfl|rfl|rfl|rfl|rfl) <;> rintro rfl <;>
      simp only [Addr.eval,E.eval,p.input] at hz <;> exact absurd hz (by decide)

theorem seed_call (hp : s.pc = pc 94) (p : Port s) (h : Hash) :
    ∃ t, Charge h s t 1 24 ∧ Called s t (s.getReg .x4 + w (256*35)) := by
  have result := seed_exact hp p h
  exact ⟨_,result.1,result.2.1⟩

theorem pair_exact (hp : s.pc = pc 136) (p : Port s) (h : Hash) :
    let t := readPair.res.toState (answer h (pair.res.toState s))
    Charge h s t 1 34 ∧ Called s t (s.getReg .x28) ∧ OffPacket s t := by
  dsimp only
  have ok : pair.res.obligs s := by
    simp only [Result.obligs,pair.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,p.input]
    decide
  let q := pair.res.toState s
  have pq : Port q := ⟨p.mode,p.input,p.len,p.output⟩
  have a := symRun_sound pair (here 136 22 (by decide)) s hp ok
  have b := Charge.hash h (symRun_ecall pair (here 136 22 (by decide)) s ok rfl) pq (by
    change Alias29.U2752.SignerLog.Direct.inside window (pc 157) = true
    decide)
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
  have before := Charge.ordinary (n := 21) (c := 21) h a
    (by rw [hp]; decide) (by rw [hp]; decide) (by decide) le_rfl
  have after := Charge.ordinary (n := 10) (c := 13) h c
    (by change 0x6a8c ≤ (pc 158).toNat; decide)
    (by change (pc 158).toNat ≤ 0x6cf8; decide) (by decide) (by decide)
  refine ⟨(before.trans b).trans after, ⟨⟨?_, f.trans (answer_frame pq h)⟩,rfl,rfl,rfl⟩,?_⟩
  · intro r hr
    cases r <;> first | exact absurd hr (by decide) | rfl
  · intro z hz
    refine (off_answer pq h z hz).trans ?_
    apply memEval_frame
    simp only [pair.res,List.mem_cons,List.not_mem_nil,or_false]
    rintro x (rfl|rfl|rfl|rfl|rfl|rfl) <;> rintro rfl <;>
      simp only [Addr.eval,E.eval,p.input] at hz <;> exact absurd hz (by decide)

theorem pair_call (hp : s.pc = pc 136) (p : Port s) (h : Hash) :
    ∃ t, Charge h s t 1 34 ∧ Called s t (s.getReg .x28) := by
  have result := pair_exact hp p h
  exact ⟨_,result.1,result.2.1⟩

theorem link_exact (hp : s.pc = pc 168) (p : Port s) (h : Hash) :
    let t := readLink.res.toState (answer h (link.res.toState s))
    Charge h s t 1 27 ∧ Called s t (s.getReg .x28 - 256) ∧ OffPacket s t := by
  dsimp only
  have ok : link.res.obligs s := by
    simp only [Result.obligs,link.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,p.input]
    decide
  let q := link.res.toState s
  have pq : Port q := ⟨p.mode,p.input,p.len,p.output⟩
  have a := symRun_sound link (here 168 15 (by decide)) s hp ok
  have b := Charge.hash h (symRun_ecall link (here 168 15 (by decide)) s ok rfl) pq (by
    change Alias29.U2752.SignerLog.Direct.inside window (pc 182) = true
    decide)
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
  have before := Charge.ordinary (n := 14) (c := 14) h a
    (by rw [hp]; decide) (by rw [hp]; decide) (by decide) le_rfl
  have after := Charge.ordinary (n := 10) (c := 13) h c
    (by change 0x6a8c ≤ (pc 183).toNat; decide)
    (by change (pc 183).toNat ≤ 0x6cf8; decide) (by decide) (by decide)
  refine ⟨(before.trans b).trans after, ⟨⟨?_, f.trans (answer_frame pq h)⟩,rfl,rfl,?_⟩,?_⟩
  · intro r hr
    cases r <;> first | exact absurd hr (by decide) | rfl
  · rw [BitVec.sub_eq_add_neg]; rfl
  · intro z hz
    refine (off_answer pq h z hz).trans ?_
    apply memEval_frame
    simp only [link.res,List.mem_cons,List.not_mem_nil,or_false]
    rintro x (rfl|rfl|rfl|rfl|rfl|rfl) <;> rintro rfl <;>
      simp only [Addr.eval,E.eval,p.input] at hz <;> exact absurd hz (by decide)

theorem link_call (hp : s.pc = pc 168) (p : Port s) (h : Hash) :
    ∃ t, Charge h s t 1 27 ∧ Called s t (s.getReg .x28 - 256) := by
  have result := link_exact hp p h
  exact ⟨_,result.1,result.2.1⟩

#print axioms off_answer
#print axioms seed_exact
#print axioms pair_exact
#print axioms link_exact
#print axioms seed_call
#print axioms pair_call
#print axioms link_call
end Alias29.U2752.Signer.Scan.RingRows.LogCharge
