import Alias29TreeRound
import Alias29TreeCoefRun
namespace Alias29.Images.Tree
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base Startup Dp
open FieldTree (CoefAt SkSeedInMem coefsM grpCoefs)
set_option maxRecDepth 4400
set_option maxHeartbeats 180000
noncomputable section

def seed128 (sk : SecretKey) := sk.extractLsb' 128 128
theorem seedAt {sk : SecretKey} {s : MachineState} (h : At s 0 (bytes sk)) :
    SkSeedInMem s (seed128 sk) := by
  have part (a : Nat) (lo : 16 ≤ a) (hi : a ≤ 24) (al : a%8=0) :
      s.getMem (BitVec.ofNat 64 a) = (seed128 sk).extractLsb' (8*(a-16)) 64 := by
    refine word64 _ _ _ al (by omega) ?_
    intro j hj
    have b : a+j < (bytes sk).length := by simp only [bytes,List.length_map,List.length_range]; omega
    have e := h _ b
    simp only [Nat.zero_add,bytes,List.getElem_map,List.getElem_range] at e
    rw [e]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi'
    simp only [seed128,BitVec.getLsbD_extractLsb',hi',show 8*j+i<64 by omega,
      show 8*(a-16)+(8*j+i)<128 by omega,decide_true,Bool.true_and]
    congr 1
    omega
  exact ⟨part 16 le_rfl (by decide) rfl,part 24 (by decide) le_rfl rfl⟩

theorem coefFrame {s t : MachineState} {co : List Nat} (h : CoeffSame s t) (c : CoefAt s coefBufA co) :
    CoefAt t coefBufA co := by
  refine ⟨c.pos,c.len,c.lt,?_,(h _ (by decide) (by decide)).trans c.last⟩
  intro i hi
  have hl := c.len
  have e := c.mem i hi
  unfold FieldTree.NodeAt at e ⊢
  refine ⟨(h _ ?_ ?_).trans e.1,(h _ ?_ ?_).trans e.2.1,(h _ ?_ ?_).trans e.2.2⟩ <;> unfold coefBufA <;> simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow, MEMORY_BYTES] <;> omega

def topOps (sk : SecretKey) (leaf : Nat → List Nat → OracleComp HashSpec Value) : Routines where
  coeff := coefsM (seed128 sk) 3 0
  node := leaf
  taped := fun t g cs => CoefAt t coefBufA cs ∧ cs.length = grpCoefs 3 g
  retains := fun e h => ⟨coefFrame e h.1,h.2⟩

def Mode.mul : Mode → Word | .key => Keygen.PC_CODE_mulmod | .sign => Sign.PC_CODE_mulmod
theorem mulCode (m : Mode) : CodeAt m.image m.mul FieldTree.mulmodC := by
  cases m
  · exact Sections.keygen_CODE_mulmod_at
  · exact Sections.sign_CODE_mulmod_at

theorem coefCode (m : Mode) : CodeAt m.image m.coefs FieldTree.coefsC := by
  cases m
  · exact Sections.keygen_CODE_coefs_at
  · exact Sections.sign_CODE_coefs_at

theorem prepareGroup {m : Mode} {i : Nat} {t : MachineState} {sk : SecretKey}
    (leaf : Nat → List Nat → OracleComp HashSpec Value)
    (hi : i < 412) (r : Regs m i t) (d : Static t sk m.metaPtr m.profilePtr) (a : CoefCall m i t) :
    SimRun m.image t ((topOps sk leaf).coeff (i/12)) 210000 (fun u co c =>
      u.pc = pos m 33 ∧ Regs m i u ∧ u.getReg .x23 = coefBufA ∧ (topOps sk leaf).taped u (i/12) co ∧
      Fixed m t u ∧ Cells t u ∧ Cash c 13 210000) := by
  have stack : FieldTree.StackOK t 80 := by unfold FieldTree.StackOK; rw [r.r2];cases m <;> decide
  have hg : i/12 < FieldTree.nGrps 3 := by change i/12<35; omega
  have h := FieldTree.coefs_run (mulCode m) (coefCode m) (by cases m <;> rfl)
    t a.pc (seed128 sk) 3 0 (i/12) coefBufA (by decide) hg (.inl rfl) stack
    (seedAt d.seed) a.layer a.tree a.group a.size a.ptr
  refine h.conseq le_rfl ?_
  rintro u cs c ⟨⟨hp,hr,hm⟩,hc,hlen,hy,hb,he⟩ _
  refine ⟨?_,r.keep hr (by decide),(hr _ (by decide)).trans a.saved,⟨hc,hlen⟩,?_,?_,hb,he.le,hy⟩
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

#print axioms prepareGroup
end
end Alias29.Images.Tree
