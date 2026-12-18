import Alias29RetainPrep
import Alias29SrLeaves
namespace Alias29.Images.Tree.Retain
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base Startup Dp FieldTree
open SparseAt (addr)
noncomputable section
set_option maxRecDepth 4600
set_option maxHeartbeats 175000
variable {m : Mode} {sk : SecretKey} {s t u : MachineState} {i : Nat} {xs : List Value}

def savedNode (i : Nat) (co : List Nat) : OracleComp HashSpec (Value × Sparse.Slots) :=
  (fun r : Res => (fromNode r.1.1,r.2)) <$> Sparse.leafM i co

theorem storeNode (i : Nat) (t : MachineState) (co : List Nat)
    (hi : i < 412) (h : Regs .sign i t) (a : LeafCall .sign i t) (b : CoefAt t coefBufA co) :
    SimRun Sign.image t (savedNode i co) 60500 (fun u p c =>
      u.pc = pos .sign 51 ∧ Regs .sign i u ∧ u.getReg .x23 = coefBufA ∧ CoeffSame t u ∧
      Fixed .sign t u ∧ Cells t u ∧ value u = p.1 ∧ (Legal p.1 ∧ InLeaf 3 (toNode p.1)) ∧ Cash c 927 74400 ∧
      Same i t u ∧ slotsAt u i p.2) := by
    have stack : StackOK t 160 := by unfold StackOK;rw [h.r2];decide
    have bound : 0xfcfb00+160 ≤ (t.getReg .x2).toNat := by rw [h.r2];decide
    have run := sparseLeaf t a.pc i co coefBufA hi (.inl rfl) b stack bound
      a.layer a.tree a.idx a.output a.len a.width a.coef
    have hlo : 423680 ≤ SparseAt.addr i 0 0 := by clear * -; unfold SparseAt.addr;omega
    have hhi : SparseAt.addr (i+1) 0 0 ≤ Mode.sign.frame := by
      clear * - hi
      change _ ≤ 16736144
      unfold SparseAt.addr;omega

    refine (SimRun.map _ run).conseq le_rfl ?_
    rintro u _ c ⟨r,⟨ret,n,rad,sl,cost⟩,rfl⟩ _
    obtain ⟨pc,g,ptr,coeff,fr,cs,e,ok,fee⟩ :=
      nodeAfter (lo:=addr i 0 0) (hi:=addr (i+1) 0 0) h a ret n (.inr hlo) hhi cost
    refine ⟨pc,g,ptr,coeff,fr,cs,e,⟨ok,by simp only [to_from]; exact rad⟩,fee,?_,sl⟩
    intro q l j
    apply ret.2.2
    simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true,stk,h.r2,leafArea]
    have hi' : (BitVec.ofNat 64 Mode.sign.frame).toNat = 16736144 := rfl
    rw [hi']
    unfold addr at j ⊢
    omega

theorem oneLeaf {co : List Nat} (h : Inv .sign sk s t i xs) (hi : i < 412)
    (pc : t.pc = pos .sign 33) (x : t.getReg .x23 = coefBufA) (tape : (topOps sk fullNode).taped t (i/12) co) :
    SimRun Sign.image t (savedNode i co) 60537 (fun u p c =>
      u.pc = nextPC .sign (i+1) ∧ Inv .sign sk s u (i+1) (xs++[p.1]) ∧
      Warm (topOps sk fullNode) u (i+1) co ∧ (Legal p.1 ∧ InLeaf 3 (toNode p.1)) ∧ Same i t u ∧ slotsAt u i p.2 ∧ Cash c 927 74437) := by
  obtain ⟨u,k,call,hu,e,eq⟩ := leaf h pc hi x
  have g := storeNode i u co hi hu.regs call ((topOps sk fullNode).retains e tape).1
  refine SimRun.then_steps_var (M:=26) (SimRun.steps_then k g) ?_
  rintro v a c ⟨f,⟨pv,r,ptr,cv,fr,cs,eqv,ok,cost,kept,sl⟩,_,rfl⟩ _
  obtain ⟨z,l,pz,hz,cz,rx,zsame⟩ := place (hu.move r fr cs) hi pv
  rw [eqv] at hz
  refine ⟨26,26,z,le_rfl,l,pz,hz,?_,ok,?_,transfer zsame (by omega) hi sl,?_⟩
  · intro ne
    rw [show (i+1)/12 = i/12 by omega]
    exact ⟨rx.trans ptr,(topOps sk fullNode).retains cz ((topOps sk fullNode).retains cv ((topOps sk fullNode).retains e tape))⟩
  · refine (eq.trans kept).trans ?_
    intro a l q
    exact zsame a l (by unfold addr at *; omega)
  · unfold Cash at *
    simp only [ExecCost.add]
    omega

#print axioms oneLeaf
end
end Alias29.Images.Tree.Retain
