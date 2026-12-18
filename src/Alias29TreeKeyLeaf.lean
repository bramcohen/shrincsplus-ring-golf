import Alias29TreeField
import Alias29TreeLeafCodes
namespace Alias29.Images.Tree
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base Dp FieldTree
set_option maxRecDepth 4800
set_option maxHeartbeats 220000
noncomputable section

def fromNode (x : Node) : Value := (nodeLo0 x,nodeLo1 x,BitVec.ofNat 64 (nodeHiBit x))
def fullNode (i : Nat) (co : List Nat) : OracleComp HashSpec Value :=
  (fun r => fromNode (Prod.fst r)) <$> htLeafM 3 0 i co []

theorem keyEntry : FullRoute Keygen.image entKG 3 := fun s pc _ =>
  directEntry tree_entKG.ht_leaf_c3 s pc 3

theorem nodeAfter {i lo hi : Nat} {m : Mode} {x : Node} {t u : MachineState} {c : ExecCost}
    (h : Regs m i t) (a : LeafCall m i t)
    (e : Ret t u Startup.callerClob [(0x1000,0x1060),(0x1600,0x1780),(0x3600,0x38d0),(lo,hi),stk t 160])
    (n : NodeRegs u .x10 .x11 .x12 x) (hlo : hi = 0 ∨ 423680 ≤ lo) (hhi : hi ≤ m.frame)
    (k : Cost c 74400 926) :
    u.pc = pos m 51 ∧ Regs m i u ∧ u.getReg .x23 = coefBufA ∧ CoeffSame t u ∧
    Fixed m t u ∧ Cells t u ∧ value u = fromNode x ∧ Legal (fromNode x) ∧ Cash c 927 74400 := by
  obtain ⟨p,r,mem⟩ := e
  have high : 0x200000+160 ≤ m.frame ∧ m.frame < 2^64 := by cases m <;> decide
  have fee : Cash c 927 74400 := ⟨Nat.le_trans k.2.1 (by decide),k.2.2.le,k.1⟩
  refine ⟨?_,h.keep r (by decide),(r _ (by decide)).trans a.saved,?_,?_,?_,?_,?_,fee⟩
  · rw [p,a.ret];cases m <;> rfl
  · intro b ba bz
    apply mem
    simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true,stk,h.r2,bv_ofNat_toNat_of_lt high.2]
    omega
  · intro b hb
    apply mem
    unfold fixedRange at hb
    simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true,stk,h.r2,bv_ofNat_toNat_of_lt high.2]
    omega
  · intro b ba bz
    apply mem
    simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true,stk,h.r2,bv_ofNat_toNat_of_lt high.2]
    omega
  · exact Prod.ext n.1 (Prod.ext n.2.1 n.2.2)
  · change (BitVec.ofNat 64 (nodeHiBit x)).toNat < 2
    have := nodeHiBit_lt2 x
    rw [bv_ofNat_toNat_of_lt (by omega)]
    exact this

theorem nodeMap {m : Mode} {i : Nat} {t : MachineState} {k lo hi : Nat}
    (h : Regs m i t) (a : LeafCall m i t)
    (hlo : hi = 0 ∨ 423680 ≤ lo) (hhi : hi ≤ m.frame) (hk : k ≤ 60500)
    {α : Type} {y : OracleComp HashSpec α} {proj : α → Node}
    {P : MachineState → α → ExecCost → Prop}
    (run : SimRun m.image t y k P)
    (f : ∀ u z c, P u z c → Ret t u Startup.callerClob [(0x1000,0x1060),(0x1600,0x1780),(0x3600,0x38d0),(lo,hi),stk t 160] ∧
      NodeRegs u .x10 .x11 .x12 (proj z) ∧ Cost c 74400 926) :
    SimRun m.image t ((fun z => fromNode (proj z)) <$> y) 60500 (fun u v c =>
      u.pc = pos m 51 ∧ Regs m i u ∧ u.getReg .x23 = coefBufA ∧ CoeffSame t u ∧
      Fixed m t u ∧ Cells t u ∧ value u = v ∧ Legal v ∧ Cash c 927 74400) := by
  refine (run.map (fun z => fromNode (proj z))).conseq hk ?_
  rintro u v c ⟨z, hz, rfl⟩ _
  obtain ⟨e,n,k⟩ := f u z c hz
  exact nodeAfter h a e n hlo hhi k

theorem standardLeaf {m : Mode} {E : TreeEnt} {pad : Word}
    (layout : TreeLayout m.image E pad) (dbl : DoubleAt m.image E) (route : FullRoute m.image E 3)
    (ep : m.ht_leaf = E.ht_leaf) {i : Nat} {t : MachineState} {co : List Nat}
    (hi : i < 412) (h : Regs m i t) (a : LeafCall m i t) (b : CoefAt t coefBufA co) :
    SimRun m.image t (fullNode i co) 60500 (fun u v c =>
      u.pc = pos m 51 ∧ Regs m i u ∧ u.getReg .x23 = coefBufA ∧ CoeffSame t u ∧
      Fixed m t u ∧ Cells t u ∧ value u = v ∧ Legal v ∧ Cash c 927 74400) := by
    have stack : StackOK t 160 := by unfold StackOK;rw [h.r2];cases m <;> decide
    have dig : ∀ j, ([] : List Nat).getD j 0 < FieldTree.htW 3 := by intro j; simp [List.getD_eq_getElem?_getD,FieldTree.htW]
    have run := htLeaf_layout layout dbl t (a.pc.trans ep) 3 0 i co [] coefBufA 0 (by decide) route hi
      (.inl rfl) b dig (.inl rfl) stack a.layer a.tree a.idx a.output a.len a.width a.coef
    exact nodeMap (lo:=0) (hi:=0) (proj:=Prod.fst) h a (.inl rfl) (Nat.zero_le _) (by decide : 58000 ≤ 60500) run
      (fun _ _ _ z => ⟨z.1,z.2.1,cost_mono z.2.2.2.2 (by decide) (by decide)⟩)
#print axioms standardLeaf
theorem keyParts (sk : SecretKey) : Parts (topOps sk fullNode) .key sk where
  setup := fun _ _ hi _ r d a => prepareGroup fullNode hi r d a
  leaf := fun _ _ _ hi r _ a h => standardLeaf (m:=.key) tree_entKG dbl_entKG keyEntry rfl hi r a h.1
#print axioms keyParts
end
end Alias29.Images.Tree
