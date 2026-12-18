import Alias29PkKey
namespace Alias29.Images.Pk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base Startup
set_option maxRecDepth 3500
set_option maxHeartbeats 90000

def finalAt (u : MachineState) (pk : PublicKey) :=
  fetch Keygen.image u = some (.base .ECALL) ∧ u.getReg .x5 = 1#64 ∧
  u.getReg .x10 = 0#64 ∧ readBuffer u 32 16 = pk

theorem afterMerge {u : MachineState} {p : Node × Node} {a : BitVec 256} (hp : u.pc = PK 27)
    (hi : RootInput u p) (ho : HoutAt u a) :
    SimRun Keygen.image u (repeats p a) 90 (fun t pk c => finalAt t pk ∧ Cost c 112 2) := by
  have j : Steps Keygen.image u 1 1 (k27.res.toState u) := blk k27 (by decide) _ hp trivial
  refine SimRun.then_steps_var (M:=7) (SimRun.steps_then j (run kgAt _ p a rfl hi ho)) ?_
  rintro v pk c ⟨d,⟨pc,h12,ht,_,hc⟩,_,rfl⟩ _
  obtain ⟨t,s,f,x5,x10,output⟩ := finish v pk pc h12 ht
  exact ⟨7,7,t,le_rfl,s,⟨f,x5,x10,output⟩,
    costAdd (costAdd (costSteps 1 1) hc) (costSteps 7 7)⟩

theorem tail {t : MachineState} {top : Option (Node × Node)} (hp : t.pc = PK 8) (h : KgResult t top) :
    SimRun Keygen.image t (root (top.getD (0,0))) 129
      (fun u pk c => finalAt u pk ∧ Cost c 150 3) := by
  obtain ⟨v,n,hn,st,pc,x1,r⟩ := load_run t hp top h
  unfold root
  refine SimRun.splice (SimRun.steps_then st (merge_run Sections.keygen_CODE_hash_merge_m_at pc r))
    (by omega) ?_
  rintro u a c ⟨d,⟨p,hi,ho,_,cost⟩,_,rfl⟩ hc
  rw [x1] at p
  refine (afterMerge (p.trans (by decide)) hi ho).conseq (by omega) ?_
  rintro z pk e ⟨f,he⟩ _
  refine ⟨f,?_⟩
  have g := costAdd (costAdd (costSteps n n) cost) he
  unfold Cost at *
  omega

#print axioms tail
end Alias29.Images.Pk
