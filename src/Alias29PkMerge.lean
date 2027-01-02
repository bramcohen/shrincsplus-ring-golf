import Alias29PkCalls
namespace Alias29.Images.Pk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base Startup ShrincsGolfCandidate.S2795.Scheme
set_option maxRecDepth 4600
set_option maxHeartbeats 215000
set_option linter.unusedSimpArgs false

def mergeCode := unpack 32 20 Sections.CODE_hash_merge_m
abbrev m0.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .sll (.reg .x17) (.c 1#64))
  let e1 : E := (.bin .or e0 (.reg .x14))
  let e2 : E := (.bin .sll e1 (.c 40#64))
  let e3 : E := (.bin .or (.reg .x10) e2)
  ⟨⟨{ RegFile.init with r5 := (.c 0#64), r6 := (.c 0x1000#64), r7 := e3, r10 := (.c 0x1000#64), r11 := (.c 64#64), r12 := (.c 0x1040#64) }, [(⟨none, 0x1038#64⟩, (.c 0#64)), (⟨none, 0x1030#64⟩, (.c 0#64)), (⟨none, 0x1028#64⟩, (.reg .x16)), (⟨none, 0x1020#64⟩, (.reg .x15)), (⟨none, 0x1018#64⟩, (.reg .x13)), (⟨none, 0x1010#64⟩, (.reg .x12)), (⟨none, 0x1008#64⟩, (.reg .x11)), (⟨none, 0x1000#64⟩, e3)], []⟩, (.c 0x1048#64), .endOfCode, 18, 18⟩
theorem m0 : (symRun {} (mergeCode.take 18) 4096#64 20) = some m0.res := by rfl
def mergeState (s : MachineState) (b : Word) := m0.res.st.toState s (pc b 18)
def request (s : MachineState) (p : Node × Node) :=
  s.getReg .x10 = 0x80003200#64 ∧ s.getReg .x11 = 0#64 ∧
  s.getReg .x12 = nodeLo0 p.1 ∧ s.getReg .x13 = nodeLo1 p.1 ∧ s.getReg .x14 = 0#64 ∧
  s.getReg .x15 = nodeLo0 p.2 ∧ s.getReg .x16 = nodeLo1 p.2 ∧ s.getReg .x17 = 0#64

theorem merge_payload {s : MachineState} {p : Node × Node} (b : Word) (h : request s p) :
    hashInput (mergeState s b) = merge p ∧ RootInput (mergeState s b) p := by
  obtain ⟨hdr,i,l,r,z,a,c,y⟩ := h
  refine ⟨?_,l,r,a,c⟩
  apply hashInput_eq_mkQuery _ ADDR_HBUF 1 le_rfl _ rfl rfl (by decide) (by decide)
  intro k hk
  interval_cases k
  · change (s.getReg .x10 ||| (((s.getReg .x17 <<< (1 : Nat)) ||| s.getReg .x14) <<< (40 : Nat))) = _
    rw [hdr,y,z]
    rfl
  all_goals first | rfl | exact i | exact l | exact r | exact a | exact c

theorem merge_run {im : Image} {b : Word} (hc : CodeAt im b mergeCode)
    {s : MachineState} {p : Node × Node} (hp : s.pc = b) (h : request s p) :
    SimRun im s (hQuery (merge p)) 20 (fun t a c =>
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧ RootInput t p ∧ HoutAt t a ∧ Frame s t ∧ Cost c 19 1) := by
  have pre : Steps im s 18 18 (mergeState s b) := by
    have g := symRun_reloc m0 rfl (CodeAt.sub hc 0 18 (by decide)) s (hp.trans (BitVec.add_zero _).symm) True.intro
    rw [show m0.res.pc.eval s = 4096#64 + 72#64 by rfl,BitVec.add_zero,bv_reloc_pc0] at g
    exact g
  have f : Frame s (mergeState s b) := ⟨SymState.regsPreserved rfl s _, outside s _ (by
    simp [m0.res,Addr.eval,E.eval])⟩
  have hf : fetch im (mergeState s b) = some (.base .ECALL) :=
    (CodeAt.fetch_at hc 18 0x00000073#32 rfl _ rfl).trans decode_ecall
  have hv := hashArgumentsValid_of (mergeState s b) ADDR_HBUF ADDR_HOUT 1 rfl rfl rfl le_rfl
    (by decide) (by decide) (by decide) (by decide)
  obtain ⟨he,hi⟩ := merge_payload b h
  have ph := SimRun.steps_then pre (SimRun.of_hash hf rfl hv he)
  refine SimRun.then_steps_var (M:=1) ph ?_
  rintro v a c ⟨d,⟨rfl,rfl⟩,_,rfl⟩ _
  let w := mergeState s b
  have hp' : (writeHash w a).pc = pc b 19 := by
    change pc b 18 + 4#64 = _
    unfold pc
    rw [BitVec.add_assoc]
    rfl
  have ret := Steps.of_ret hc 19 rfl _ hp'
  have hw : w.getReg .x12 = ADDR_HOUT := rfl
  have mem (x : Word) (hx : x.toNat < 4160 ∨ 4192 ≤ x.toNat) :
      (writeHash w a).getMem x = w.getMem x := by
    apply writeHash_getMem_ne <;> rw [hw] <;> intro e <;> rw [e] at hx <;> simp [ADDR_HOUT] at hx
  have hm := writeHash_getMem_words w a
  rw [hw] at hm
  refine ⟨1,1,_,le_rfl,ret,rfl,?_,?_,?_,le_rfl,rfl,rfl⟩
  · exact ⟨(mem _ (by decide)).trans hi.1,(mem _ (by decide)).trans hi.2.1,
      (mem _ (by decide)).trans hi.2.2.1,(mem _ (by decide)).trans hi.2.2.2⟩
  · intro j hj
    interval_cases j
    exacts [hm.1,hm.2.1,hm.2.2.1,hm.2.2.2]
  · refine f.trans ⟨?_,?_⟩
    · intro r hr
      exact MachineState.getReg_setPC.trans (writeHash_regsPreserved _ w a r hr)
    · intro x hx
      exact MachineState.getMem_setPC.trans (mem x (by
        have := hx (4096,4192) (by simp [hashBufRange]);omega))

#print axioms merge_run
end Alias29.Images.Pk
