import Alias29RetainCalls
namespace Alias29.Images.Tree.Retain
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base Startup Dp FieldTree
open SparseAt (addr)
noncomputable section
set_option maxRecDepth 4600
set_option maxHeartbeats 175000
variable {m : Mode} {sk : SecretKey} {s t u : MachineState} {i : Nat} {xs : List Value}
theorem prepareGroup {m : Mode} {i : Nat} {t : MachineState} {sk : SecretKey}
    (leaf : Nat → List Nat → OracleComp HashSpec Value)
    (hi : i < 412) (r : Regs m i t) (d : Static t sk m.metaPtr m.profilePtr) (a : CoefCall m i t) :
    SimRun m.image t ((topOps sk leaf).coeff (i/12)) 210000 (fun u co c =>
      u.pc = pos m 33 ∧ Regs m i u ∧ u.getReg .x23 = coefBufA ∧ (topOps sk leaf).taped u (i/12) co ∧
      Fixed m t u ∧ Cells t u ∧ Same i t u ∧ Cash c 13 210000) := by
  have stack : FieldTree.StackOK t 80 := by unfold FieldTree.StackOK; rw [r.r2];cases m <;> decide
  have hg : i/12 < FieldTree.nGrps 3 := by change i/12<35; omega
  have h := FieldTree.coefs_run (mulCode m) (coefCode m) (by cases m <;> rfl)
    t a.pc (seed128 sk) 3 0 (i/12) coefBufA (by decide) hg (.inl rfl) stack
    (seedAt d.seed) a.layer a.tree a.group a.size a.ptr
  refine h.conseq le_rfl ?_
  rintro u cs c ⟨⟨hp,hr,hm⟩,hc,hlen,hy,hb,he⟩ _
  refine ⟨?_,r.keep hr (by decide),(hr _ (by decide)).trans a.saved,⟨hc,hlen⟩,?_,?_,?_,hb,he.le,hy⟩
  · rw [hp,a.ret];cases m <;> rfl
  · intro addr ha
    apply hm
    simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true,FieldTree.stk,r.r2]
    unfold fixedRange at ha
    have bound : 0x200000+80 ≤ m.frame ∧ m.frame < 2^64 := by cases m <;> decide
    rw [bv_ofNat_toNat_of_lt bound.2,show coefBufA.toNat=23552 from rfl]
    omega
  · intro addr ha hz
    apply hm
    simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true,FieldTree.stk,r.r2]
    have bound : 0x200000+80 ≤ m.frame ∧ m.frame < 2^64 := by cases m <;> decide
    rw [bv_ofNat_toNat_of_lt bound.2,show coefBufA.toNat=23552 from rfl]
    omega

  · intro addr ha hz
    apply hm
    simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true,FieldTree.stk,r.r2]
    have bound : 0xfcfb00+80 ≤ m.frame ∧ m.frame < 2^64 := by cases m <;> decide
    rw [bv_ofNat_toNat_of_lt bound.2,show coefBufA.toNat=23552 from rfl]
    unfold SparseAt.addr at hz
    omega

variable {old co : List Nat}
theorem prepRound (h : Inv m sk s t i xs) (hi : i < 412)
    (pc : t.pc = pos m 20) (w : Warm (topOps sk fullNode) t i old) :
    SimRun m.image t ((topOps sk fullNode).prepare i old) (prepFuel i) (fun u co c =>
      u.pc = pos m 33 ∧ Inv m sk s u i xs ∧ u.getReg .x23 = coefBufA ∧ (topOps sk fullNode).taped u (i/12) co ∧
      Same i t u ∧ Cash c (13*refresh i) (prepFuel i)) := by
  unfold Routines.prepare prepFuel refresh
  by_cases z : i%12=0
  · simp only [if_pos z]
    obtain ⟨u,k,req,hu,same⟩ := coef h pc hi z
    refine (SimRun.steps_then k (prepareGroup fullNode hi hu.regs hu.data req)).conseq (by decide) ?_
    rintro v a c ⟨f,⟨pv,r,x,ta,fr,cs,l,cost⟩,_,rfl⟩ _
    refine ⟨pv,hu.move r fr cs,x,ta,same.trans l,?_⟩
    unfold Cash at *
    simp only [ExecCost.add]
    omega
  · simp only [if_neg z]
    obtain ⟨u,k,p',hu,x,e,l⟩ := skip h pc hi z
    refine (SimRun.of_steps_val old k).conseq (by decide) ?_
    rintro _ _ _ ⟨rfl,rfl,rfl⟩ _
    exact ⟨p',hu,x.trans (w z).1,(topOps sk fullNode).retains e (w z).2,l,by unfold Cash;decide⟩


#print axioms prepRound
end
end Alias29.Images.Tree.Retain
