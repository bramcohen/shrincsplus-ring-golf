import HT3MarksStart
import HT3DiscloseRun

set_option maxRecDepth 10000
set_option maxHeartbeats 1400000
namespace Alias29.U2752.Signer.HT3Marks
open ShrincsGolf RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images.FieldTree
open LeafMark
section
open HT3Disclose (Stored stored_iff)
open Alias29.U2752.Top (Leaf endpoints)
variable {s t u v : MachineState} {f d n X count : Nat} {es : List Node}
  {h : Hash} {x : Node}

theorem Ends.extend_mode {m : Mode} (ends : Ends s d es) (q : LeafAll.Chain m h s u f n d t)
    (hd : d < 22) (last : End u d x) : Ends u (d+1) (es ++ [x]) := by
  have prior : Ends u d es := by
    apply ends.keep hd.le
    intro p lo hi
    exact q.keep hd p ⟨.inr (.inl (by omega)),fun _ => ⟨.inl (by omega),.inl (by omega)⟩⟩
      (.inl hi)
  refine ⟨by rw [List.length_append,prior.length]; rfl,?_⟩
  intro j hj
  rw [List.getD_eq_getElem?_getD]
  by_cases lt : j < d
  · rw [List.getElem?_append_left (by rw [prior.length]; exact lt)]
    rw [← List.getD_eq_getElem?_getD]
    exact prior.get j lt
  · have : j = d := by omega
    subst j
    rw [List.getElem?_append_right (by rw [prior.length]), prior.length, Nat.sub_self]
    exact last

theorem Ends.extend (ends : Ends s d es) (q : LeafAll.Chain .sign h s u f n d t)
    (hd : d < 22) (last : End u d x) : Ends u (d+1) (es ++ [x]) :=
  Ends.extend_mode ends q hd last

def Slice (t : MachineState) (f d count : Nat) (ys : Leaf) :=
  ∀ i < count, ∀ j < Top.width (d+i),
    Stored t (LeafMark.index f (d+i) j) ((ys.getD i []).getD j 0)

theorem chains (path : LeafAll.Via .sign h f n d s t)
    (stop : d+count = 22) (a : Inputs s f n X) (ends : Ends s d es) :
    let ys := evalWithAnswerFn h (Top.chains f (coefsOf n X) count d es)
    Slice t f d count ys ∧ Ends t 22 (es ++ endpoints ys) := by
  induction path generalizing es count with
  | endAt u =>
    have : count = 0 := by omega
    subst count
    refine ⟨fun i hi => False.elim (by omega), ?_⟩
    change Ends u 22 (es ++ [])
    rwa [List.append_nil]
  | @next d s u t v hd q rest ih =>
    cases count with
    | zero => omega
    | succ count =>
      have stop' : d+1+count = 22 := by omega
      have m := from_table q hd a ends
      obtain ⟨tail,fini⟩ := ih stop' (a.next q hd) (ends.extend q hd m.endpoint)
      have later := Retained.chains rest a.bound stop'
      simp only [Top.chains,evalWithAnswerFn_bind,evalWithAnswerFn_pure]
      refine ⟨?_,?_⟩
      · rintro (_|i) hi j hj
        · change j < Top.width d at hj
          have small : j ≤ LeafMark.last d := by rw [HT3Disclose.last_eq]; omega
          rw [Nat.add_zero,List.getD_cons_zero,stored_iff,later.keep _ (by
            rw [← next_chain]; unfold LeafMark.index; omega)]
          simpa only [Nat.zero_add] using stored_iff.mp (m.saved j small)
        · rw [List.getD_cons_succ]
          rw [show d+(i+1) = d+1+i by omega] at hj ⊢
          exact tail i (by omega) j hj
      · rw [List.append_assoc] at fini
        exact fini

theorem leaf (path : LeafAll.Via .sign h f n 0 s t) (a : Inputs s f n X) :
    let lf := evalWithAnswerFn h (Top.leafMarks f (coefsOf n X))
    HT3Disclose.Loaded t f lf ∧ Ends t 22 (endpoints lf) := by
  have full (lf : Leaf) (p : Slice t f 0 22 lf ∧ Ends t 22 ([] ++ endpoints lf)) :
      HT3Disclose.Loaded t f lf ∧ Ends t 22 (endpoints lf) := by
    refine ⟨?_,p.2⟩
    simpa only [Slice,HT3Disclose.Loaded,Nat.zero_add] using p.1
  unfold Top.leafMarks
  exact full _ (chains (count := 22) (es := []) path rfl a ⟨rfl,by simp⟩)
end
section
variable {s t u : MachineState} {f g j X : Nat} {h : Hash} {lf : Top.Leaf}

def Triple (s : MachineState) (f : Nat) (xs : Node × Node × Node) :=
  NodeAt s (triples f) xs.1 ∧
  NodeAt s (triples f + 24) xs.2.1 ∧
  NodeAt s (triples f + 48) xs.2.2

theorem exported (out : Exported s t f) (ends : Ends s 22 (Top.endpoints lf)) :
    Triple t f (Top.triple lf) := by
  have node (i : Nat) (hi : i < 3) :
      NodeAt t (triples f + BitVec.ofNat 64 (8*(3*i))) ((Top.endpoints lf).getD (19+i) 0) := by
    obtain ⟨lo,mid,high⟩ := ends.get (19+i) (by omega)
    refine ⟨(out.words _ (by omega)).trans ?_,?_,?_⟩
    · interval_cases i <;> exact lo
    · rw [BitVec.add_assoc,show 8#64 = BitVec.ofNat 64 (8*1) from rfl,
        ← BitVec.ofNat_add,← Nat.mul_add,out.words _ (by omega)]
      interval_cases i <;> exact mid
    · rw [BitVec.add_assoc,show 16#64 = BitVec.ofNat 64 (8*2) from rfl,
        ← BitVec.ofNat_add,← Nat.mul_add,out.words _ (by omega)]
      interval_cases i <;> exact high
  have first := node 0 (by decide)
  rw [show BitVec.ofNat 64 (8*(3*0)) = 0#64 from rfl,BitVec.add_zero] at first
  exact ⟨first,node 1 (by decide),node 2 (by decide)⟩

theorem export_kept (out : Exported s t f) (hf : f < 412) : Retained.Kept s t := by
  apply Retained.Kept.of_frame
  intro p hp
  have far := hp.1
  apply out.frame
  intro i hi
  apply ne_of_apply_ne BitVec.toNat
  rw [BitVec.toNat_add, triples_nat hf, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show 8*i < 2^64 by omega),Nat.mod_eq_of_lt (by omega)]
  omega
end
section
open LeafAll (digits leafSteps leafCycles AtChain all_chains digit_range loopRegs)
variable {s t u : MachineState} {g j X r : Nat} {h : Hash}

def value (h : Hash) (g j X : Nat) : Top.Leaf :=
  evalWithAnswerFn h (Top.leafMarks (12*g+j) (coefsOf (digits g) X))

structure Built (h : Hash) (s t : MachineState) (g j X : Nat) : Prop where
  runs : Runs .sign h s t (leafSteps .sign g j) (leafCycles .sign g j) 923
  actual : LeafAll.Outcome .sign h s t g j
  retained : Retained.Range h s t (945*(12*g+j)) (945*(12*g+j+1)) (leafSteps .sign g j)
  bank : HT3Disclose.Loaded t (12*g+j) (value h g j X)
  triple : Triple t (12*g+j) (Top.triple (value h g j X))

theorem run_parts (entry : LeafAll.Entry .sign s g j) (hj : j < LeafMark.size g)
    (tree : s.getMem 0x2008 = 0) (table : LeafPoly.Coefficients s (digits g) X)
    (h : Hash) :
    ∃ u v t k1 c1 k2 c2,
      k1 + LeafAll.chainSteps .sign (digits g) 0 22 + k2 = leafSteps .sign g j ∧
      Steps Signer.image s k1 c1 u ∧ Inputs u (12*g+j) (digits g) X ∧
      Ends u 0 [] ∧ LeafAll.Via .sign h (12*g+j) (digits g) 0 u v ∧
      Steps Signer.image v k2 c2 t ∧ Built h s t g j X := by
  have hf : 12*g+j < 412 := by unfold LeafMark.size at hj; omega
  obtain ⟨u,setup,pc,digit,ends,ptr,regs,mem⟩ := leaf_start .sign entry.pc entry.leaf
  have first : AtChain .sign u (12*g+j) (digits g) 0 :=
    ⟨pc,⟨(regs _ (by decide)).trans entry.ports.mode,(regs _ (by decide)).trans entry.ports.input,
      (regs _ (by decide)).trans entry.ports.len,(regs _ (by decide)).trans entry.ports.output,
      (regs _ (by decide)).trans entry.ports.radix⟩,
      (regs _ (by decide)).trans entry.top,ends,digit,ptr⟩
  have inp : Inputs u (12*g+j) (digits g) X :=
    ⟨hf,(digit_range g).2,(regs _ (by decide)).trans entry.leaf,
      by rw [regs _ (by decide),entry.offset,show (12*g+j)%12 = j by unfold LeafMark.size at hj; omega],
      (mem _).trans tree,fun i hi => by rw [← table i hi,LeafPoly.words,LeafPoly.words,mem,mem,mem]⟩
  obtain ⟨v,loops,path,exit⟩ := all_chains first hf (digit_range g).1 (digit_range g).2 h
  obtain ⟨bank,values⟩ := leaf path inp
  have kept : RegsPreserved (.x28 :: loopRegs) s v :=
    regs.trans path.regs (by decide) (by decide)
  obtain ⟨t,finish,out⟩ := dispatch (m := .sign) exit.pc exit.ends hj
    ((kept _ (by decide)).trans entry.dst) ((kept _ (by decide)).trans entry.leaf)
    ((kept _ (by decide)).trans entry.count) ((kept _ (by decide)).trans entry.offset)
  have runs : Runs .sign h s t (leafSteps .sign g j) (leafCycles .sign g j) 923 :=
    LeafAll.join (LeafAll.join (LeafAll.steps setup) loops) (LeafAll.steps finish)
  obtain ⟨w,range,actual⟩ := Retained.leaf entry hj h
  have eq := range.trace.unique ⟨_,_,runs⟩
  subst w
  exact ⟨u,v,t,_,_,_,_,rfl,setup,inp,⟨rfl,by simp⟩,path,finish,runs,actual,range,
    bank.keep hf (export_kept out.output hf),exported out.output values⟩

theorem run (entry : LeafAll.Entry .sign s g j) (hj : j < LeafMark.size g)
    (tree : s.getMem 0x2008 = 0) (table : LeafPoly.Coefficients s (digits g) X)
    (h : Hash) : ∃ t, Built h s t g j X := by
  obtain ⟨_,_,t,_,_,_,_,_,_,_,_,_,_,b⟩ := run_parts entry hj tree table h
  exact ⟨t,b⟩

theorem Built.disclose (a : Built h s t g j X) (entry : HT3Disclose.Entry u)
    (pick : Retained.selectedLeaf u = 12*g+j) (kept : Retained.SelectionsKept t u)
    (out : UpperDecode.Output .three u r) (hr : r < Uniform2752.CountScreen.newNX 3) :
    ∃ v, HT3Disclose.Run u v (value h g j X) (HT3Disclose.digits r) := by
  have d := HT3Disclose.Decoded.of_output out hr
  have bank := a.bank; rw [← pick] at bank
  exact HT3Disclose.run entry d (Top.leaf_shape _ _ _) (bank.selected kept d)
end
#print axioms run
#print axioms Built.disclose
end Alias29.U2752.Signer.HT3Marks
