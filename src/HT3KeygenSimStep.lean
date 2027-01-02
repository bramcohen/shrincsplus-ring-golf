import HT3KeygenSimLoop
import HT3CoeffTable
import HT3LeafSimBody

set_option maxRecDepth 10000
set_option maxHeartbeats 1400000
namespace Alias29.U2752.Keygen.LeafSim
section
open ShrincsGolf RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images.FieldTree LeafMark Signer.HT3Marks
open LeafAll (AtChain digits digit_range leafSteps leafCycles loopRegs OutsideLeaf)
open Signer.HT3Coeff (Table)
variable {s : MachineState} {g j X : Nat}

private theorem separate {f : Nat} (hf : f < 412) {p : Word}
    (far : OutsideLeaf .keygen f p) (i : Nat) (hi : i < 9) :
    p ≠ triples f + BitVec.ofNat 64 (8*i) := by
  have out := far.2
  apply ne_of_apply_ne BitVec.toNat
  rw [BitVec.toNat_add,triples_nat hf,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show 8*i < 2^64 by omega),Nat.mod_eq_of_lt (by omega)]
  omega

theorem leaf (entry : LeafAll.Entry .keygen s g j) (hj : j < LeafMark.size g)
    (table : Table s g X) :
    SimRun Image2752.image s (Top.leafMarks (12*g+j) (coefsOf (digits g) X))
      (leafSteps .keygen g j)
      (fun t lf c => ∃ v, Dispatched .keygen v t g j ∧ RegsPreserved (.x28 :: loopRegs) s v ∧
        (∀ p, OutsideLeaf .keygen (12*g+j) p → t.getMem p = s.getMem p) ∧
        Triple t (12*g+j) (Top.triple lf) ∧
        c = ⟨leafSteps .keygen g j,leafCycles .keygen g j,923,923⟩) := by
  have hf : 12*g+j < 412 := by unfold LeafMark.size at hj; omega
  obtain ⟨u,setup,pc,digit,ends,ptr,regs,mem⟩ := leaf_start .keygen entry.pc entry.leaf
  have first : AtChain .keygen u (12*g+j) (digits g) 0 :=
    ⟨pc,⟨(regs _ (by decide)).trans entry.ports.mode,(regs _ (by decide)).trans entry.ports.input,
      (regs _ (by decide)).trans entry.ports.len,(regs _ (by decide)).trans entry.ports.output,
      (regs _ (by decide)).trans entry.ports.radix⟩,
      (regs _ (by decide)).trans entry.top,ends,digit,ptr⟩
  have inp : Inputs u (12*g+j) (digits g) X := by
    refine ⟨hf,(digit_range g).2,(regs _ (by decide)).trans entry.leaf,?_,
      (mem _).trans table.tree,?_⟩
    · rw [regs _ (by decide),entry.offset,show (12*g+j)%12 = j by unfold LeafMark.size at hj; omega]
    · intro i hi
      rw [← table.coeff i hi,LeafPoly.words,LeafPoly.words,mem,mem,mem]
  have run := SimRun.steps_then setup (chains inp first (digit_range g).1)
  unfold leafSteps
  refine SimRun.then_steps_var (M := exitCost g j) run ?_
  rintro v lf _ ⟨_,⟨exit,values,rv,mv,rfl⟩,_,rfl⟩ _
  have kept : RegsPreserved (.x28 :: loopRegs) s v :=
    regs.trans rv (by decide) (by decide)
  obtain ⟨t,finish,out⟩ := dispatch (m := .keygen) exit.pc exit.ends hj
    ((kept _ (by decide)).trans entry.dst) ((kept _ (by decide)).trans entry.leaf)
    ((kept _ (by decide)).trans entry.count) ((kept _ (by decide)).trans entry.offset)
  refine ⟨_,_,t,le_rfl,finish,v,out,kept,?_,exported out.output values,rfl⟩
  intro p hp
  exact (out.output.frame p (separate hf hp)).trans ((mv p hp.1).trans (mem p))
end
section
theorem leafStep : LeafStep := by
  intro s g j X entry hj table
  refine (leaf entry hj table).conseq le_rfl ?_
  rintro t lf c ⟨v,out,kept,frame,values,price⟩ _
  refine ⟨⟨?_,kept.trans out.regs (by decide) (by decide),frame,
    out.dst,out.leaf,out.withinGroup,values⟩,price⟩
  rw [out.pc,kept .x1 (by decide)]
end
#print axioms leafStep
end Alias29.U2752.Keygen.LeafSim
