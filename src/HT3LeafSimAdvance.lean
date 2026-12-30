import HT3LeafSimRefresh
import HT3CoeffFrame

/-! Iterate the actual dispatch, with the current group and position
computed from the same leaf counter as Top.walk. -/
namespace Alias29.U2752.Keygen.LeafSim
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images.FieldTree
open Alias29.Images.Tree (seed128)
open LeafMark LeafAll Signer.HT3Coeff
open Signer.HT3Marks (Triple)
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

variable {sk : SecretKey} {s t u : MachineState} {i g j X : Nat} {co : List Nat}

variable {lf : Top.Leaf}

private theorem next_cursor (a : Prepared s i co) (key : TreeLeaf.Seed s (seed128 sk))
    (b : Body s t (i/12) (i%12) lf) (hi : i < 412) : Cursor sk t (i+1) co := by
  have e := a.entry
  have ports : Ports t :=
    ⟨(b.regs _ (by decide)).trans e.ports.mode,(b.regs _ (by decide)).trans e.ports.input,
      (b.regs _ (by decide)).trans e.ports.len,(b.regs _ (by decide)).trans e.ports.output,
      (b.regs _ (by decide)).trans e.ports.radix⟩
  obtain ⟨X,table,coeq⟩ := a.table
  have kept := table.preserve b.frame
  have low (p : Word) (h : p.toNat < 0x2000) : t.getMem p = s.getMem p := by
    apply b.frame
    unfold OutsideLeaf OutsideLoop Outside
    exact ⟨⟨⟨.inl h,by intro e; contradiction⟩,.inl (by omega)⟩,.inl (by omega)⟩
  refine ⟨⟨(low _ (by decide)).trans key.lo,(low _ (by decide)).trans key.hi⟩,?_,?_,?_⟩
  · intro bound first
    have last : ¬ i%12+1 < LeafMark.size (i/12) := by unfold LeafMark.size; omega
    have more : i/12 < 34 := by omega
    have index : 12*(i/12)+i%12+1 = 12*((i+1)/12) := by omega
    have pc := b.pc
    rw [nextPC,if_neg last,if_pos more] at pc
    exact ⟨pc,(by rw [← index]; exact b.dst),(by rw [← index]; exact b.leaf),ports.mode,ports.input,ports.len,ports.radix,kept.tree⟩
  · intro bound other
    have more : i%12+1 < LeafMark.size (i/12) := by unfold LeafMark.size; omega
    have group : (i+1)/12 = i/12 := by omega
    have offset : (i+1)%12 = i%12+1 := by omega
    constructor
    · rw [group,offset]
      refine ⟨b.pc.trans (if_pos more),ports,(b.regs _ (by decide)).trans e.top,
        ?_,?_,(b.regs _ (by decide)).trans e.count,b.offset⟩
      · rw [← Nat.add_assoc]; exact b.dst
      · rw [← Nat.add_assoc]; exact b.leaf
    · rw [group]
      exact ⟨X,kept,coeq⟩
  · intro done
    have last : ¬ i%12+1 < LeafMark.size (i/12) := by unfold LeafMark.size; omega
    have stop : ¬ i/12 < 34 := by omega
    have index : 12*(i/12)+i%12+1 = 412 := by omega
    refine ⟨?_,?_,?_⟩
    · rw [b.pc,nextPC,if_neg last,if_neg stop,b.regs .x1 (by decide)]
    · rw [b.dst,index]
    · rw [b.leaf,index]
      rfl

structure KeptFrame (s t : MachineState) (i : Nat) : Prop where
  link : t.getReg .x1 = s.getReg .x1
  stack : t.getReg .x2 = s.getReg .x2
  frame : ∀ p : Word, Safe p →
    (p.toNat < 0x80000 + 72*i ∨ 0x80000 + 72*412 ≤ p.toNat) → t.getMem p = s.getMem p

theorem KeptFrame.earlier (a : KeptFrame s t i) : Earlier s t i := by
  intro p lo hi
  apply a.frame p _ (.inl hi)
  unfold Safe LeafPoly.OutsideCoeffs LeafPoly.OutsideAnswers OutsideLoop Outside
  exact ⟨⟨by omega,by omega⟩,⟨⟨by omega,by intro e; contradiction⟩,by omega⟩,by omega⟩

theorem KeptFrame.trans (a : KeptFrame s t i) (b : KeptFrame t u (i+1)) : KeptFrame s u i :=
  ⟨b.link.trans a.link,b.stack.trans a.stack,
    fun p h bound => (b.frame p h (by omega)).trans (a.frame p h bound)⟩

def visit (sk : SecretKey) (i : Nat) (co : List Nat) : OracleComp HashSpec (List Nat × Top.Leaf) :=
  Top.refresh sk i co >>= fun co' => (fun lf => (co',lf)) <$> Top.leafMarks i co'

def visitCost (i : Nat) : ExecCost := (refreshCost i).add (cost (i/12) (i%12))

theorem visit_sim (one : LeafStep) (cur : Cursor sk s i co) (hi : i < 412) :
    SimRun Image2752.image s (visit sk i co) (visitCost i).steps (fun t r c =>
      Cursor sk t (i+1) r.1 ∧ KeptFrame s t i ∧ Triple t i (Top.triple r.2) ∧ c = visitCost i) := by
  have index : 12*(i/12)+i%12 = i := by omega
  have pos : i%12 < LeafMark.size (i/12) := by unfold LeafMark.size; omega
  have next (u : MachineState) (cs : List Nat) (a : Refreshed sk s u i cs) :
      SimRun Image2752.image u ((fun lf => (cs,lf)) <$> Top.leafMarks i cs)
        (cost (i/12) (i%12)).steps (fun t r c =>
          r.1 = cs ∧ Body u t (i/12) (i%12) r.2 ∧ c = cost (i/12) (i%12)) := by
    obtain ⟨X,table,rfl⟩ := a.data.table
    have body := one a.data.entry pos table
    rw [index] at body
    refine (SimRun.map (fun lf => (coefsOf (digits (i/12)) X,lf)) body).conseq le_rfl ?_
    rintro t _ c ⟨lf,b,rfl⟩ -
    exact ⟨rfl,b⟩
  refine (SimRun.bind (refresh cur hi)
    (ideal₂ := fun cs => (fun lf => (cs,lf)) <$> Top.leafMarks i cs)
    (P₂ := fun u cs _ t r c => r.1 = cs ∧ Body u t (i/12) (i%12) r.2 ∧
      c = cost (i/12) (i%12)) (m₂ := (cost (i/12) (i%12)).steps)
    (fun u cs _ h _ => next u cs h.1)).conseq le_rfl ?_
  rintro t r c ⟨u,cs,k,l,⟨a,rfl⟩,_,⟨rfl,b,rfl⟩,_,rfl⟩ -
  have exported := b.triple
  rw [index] at exported
  refine ⟨next_cursor a.data a.key b hi,⟨(b.regs _ (by decide)).trans a.link,
    (b.regs _ (by decide)).trans a.stack,?_⟩,exported,rfl⟩
  intro p safe bound
  exact (b.frame p ⟨safe.2.1,by omega⟩).trans (a.frame p safe)

#print axioms visit_sim
end Alias29.U2752.Keygen.LeafSim
