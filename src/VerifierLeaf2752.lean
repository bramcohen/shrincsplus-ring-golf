import VerifierLeafDispatch
import VerifierLeafReduce

/-! Execute the verifier leaf from the final absorbing chain to the
tree entry at PC 11008. Give both exact oracle simulation and a
budget for all possible replies. -/
namespace Alias29.U2752.Verifier.Leaf
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open PairWrite (Ends src)
open LeafDispatch (Answer Ports Block)
open VerifyPlan (candidate)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1450000
open OracleComp
open ShrincsGolfCandidate.S2795.Scheme (hQuery evalWithAnswerFn_hQuery)
open LeafDispatch (ordinary rest)

def Packet.next (p : Packet) (a : Answer) : OracleComp HashSpec Answer :=
  if candidate.doubled p.layer then hQuery (p.repeatQuery a) else pure a

def Packet.run (p : Packet) : OracleComp HashSpec Answer := hQuery p.query >>= p.next

variable {s u v : MachineState} {l : Fin 4} {xs : Ends} {k : Fin 4} {sig : Wire.Sig2752 k}
  {p : Packet}

theorem Ready.suffix (r : Ready v p) (a : Answer) :
    SimRun image (writeHash v a) (p.next a) (rest p.layer).steps
      (fun t b c => LeafDispatch.Output v t b ∧ c = rest p.layer) := by
  have path := r.path a
  unfold Packet.next rest
  split
  · rename_i twice
    rw [if_pos twice] at path
    obtain ⟨t,st,q,done⟩ := path
    have h := SimRun.steps_then st (SimRun.of_hash q.op q.mode q.valid q.input)
    refine h.conseq le_rfl ?_
    rintro _ b _ ⟨_,⟨rfl,rfl⟩,_,rfl⟩ _
    exact ⟨done b,rfl⟩
  · rename_i once
    rw [if_neg once] at path
    obtain ⟨t,st,out⟩ := path
    refine (SimRun.of_steps_val a st).conseq le_rfl ?_
    rintro _ _ _ ⟨rfl,rfl,rfl⟩ _
    exact ⟨out,rfl⟩

theorem Ready.sim (r : Ready v p) :
    SimRun image v p.run (LeafDispatch.total p.layer).steps
      (fun t a c => LeafDispatch.Output v t a ∧ c = LeafDispatch.total p.layer) := by
  have q := r.first
  have ask := SimRun.of_hash q.op q.mode q.valid q.input
  have run := SimRun.bind (ideal₂ := p.next) (m₂ := (rest p.layer).steps)
    (P₂ := fun _ _ _ t b c => LeafDispatch.Output v t b ∧ c = rest p.layer) ask
    (by rintro _ a _ ⟨rfl,rfl⟩ _; exact r.suffix a)
  refine run.conseq ?_ ?_
  · unfold LeafDispatch.total ordinary rest VerifyPlan.leaf
    cases candidate.doubled p.layer <;> exact le_rfl
  · rintro _ _ _ ⟨_,_,_,_,⟨_,rfl⟩,_,⟨out,rfl⟩,_,rfl⟩ _
    refine ⟨out,?_⟩
    unfold LeafDispatch.total ordinary rest VerifyPlan.leaf
    cases candidate.doubled p.layer <;> rfl

def cost (l : Fin 4) :=
  (ExecCost.mk 34 34 0 0).add ((LeafDispatch.total l).add ⟨11,14,0,0⟩)

def residual (l : Fin 4) := 34 + (ordinary l + 14)

theorem prices_exact : ∀ l : Fin 4,
    (cost l,residual l) = if l = 0 ∨ l = 3 then (⟨50,182,1,1⟩,52) else (⟨59,320,2,2⟩,60) :=
  by decide +kernel

theorem Entry.sim (e : Entry s u l xs) (fields : FixedWire.Fields u sig) :
    SimRun image u (packet s sig l xs).run (cost l).steps
      (fun z a c => Done s u z l a ∧ c = cost l) := by
  have run := (e.ready fields).sim
  have body : SimRun image (start u) (packet s sig l xs).run ((LeafDispatch.total l).steps + 11)
      (fun z a c => Done s u z l a ∧ c = (LeafDispatch.total l).add ⟨11,14,0,0⟩) := by
    refine run.then_steps_var (M := 11) ?_
    rintro t a _ ⟨out,rfl⟩ _
    obtain ⟨st,done⟩ := e.finish out
    exact ⟨11,14,_,le_rfl,st,done,rfl⟩
  refine (SimRun.steps_then e.steps body).conseq le_rfl ?_
  rintro _ _ _ ⟨_,⟨done,rfl⟩,_,rfl⟩ _
  exact ⟨done,rfl⟩

theorem Entry.segment (e : Entry s u l xs) (fields : FixedWire.Fields u sig) :
    Segment image (fun z => ∃ a, Done s u z l a) u (candidate.leaf l) (residual l) := by
  refine .steps e.steps ((e.ready fields).segment.bind (b' := 0) (o' := 14) ?_)
  rintro t ⟨a,out⟩
  obtain ⟨st,done⟩ := e.finish out
  exact .steps st (.next ⟨a,done⟩)

/-- The same requests evaluated at a fixed answer function. The
dispatcher is entered with the first HASH still to run. -/
theorem Ready.eval (r : Ready v p) (h : Hash) :
    ∃ t, LeafDispatch.Output v t (evalWithAnswerFn h p.run) ∧
      ∀ fuel, evalWithAnswerFn h (Riscv.execute image (fuel + (LeafDispatch.total p.layer).steps) v) =
        (evalWithAnswerFn h (Riscv.execute image fuel t)).charge
          (LeafDispatch.total p.layer).cycles (candidate.leaf p.layer) := by
  have q := r.first
  have path := r.path (h p.query)
  rw [Packet.run,evalWithAnswerFn_bind,evalWithAnswerFn_hQuery,Packet.next]
  simp only [LeafDispatch.total,ordinary,VerifyPlan.leaf]
  by_cases flag : candidate.doubled p.layer = true
  · rw [if_pos flag] at path
    obtain ⟨t,st,q',done⟩ := path
    simp only [if_pos flag,evalWithAnswerFn_hQuery]
    refine ⟨_,done _,fun fuel => ?_⟩
    rw [show fuel + (12 + 2) = fuel + 1 + 12 + 1 from rfl,
      evaluated_hash_step h _ q.op q.mode q.valid,q.input,st.execute,evalWithAnswerFn_map,
      evaluated_hash_step h _ q'.op q'.mode q'.valid,q'.input,charge_charge,charge_charge]
    rfl
  · rw [if_neg flag] at path
    obtain ⟨t,st,out⟩ := path
    simp only [if_neg flag,evalWithAnswerFn_pure]
    refine ⟨t,out,fun fuel => ?_⟩
    rw [evaluated_hash_step h _ q.op q.mode q.valid,q.input,st.execute,evalWithAnswerFn_map,
      charge_charge]
    rfl

theorem Entry.eval (e : Entry s u l xs) (fields : FixedWire.Fields u sig) (h : Hash) :
    ∃ z, Done s u z l (evalWithAnswerFn h (packet s sig l xs).run) ∧
      ∀ fuel, evalWithAnswerFn h (Riscv.execute image (fuel + (cost l).steps) u) =
        (evalWithAnswerFn h (Riscv.execute image fuel z)).charge (cost l).cycles (candidate.leaf l) := by
  obtain ⟨t,out,run⟩ := (e.ready fields).eval h
  obtain ⟨st,done⟩ := e.finish out
  simp only [show (packet s sig l xs).layer = l from rfl] at run
  refine ⟨_,done,fun fuel => ?_⟩
  have len : (cost l).steps = 11 + (LeafDispatch.total l).steps + 34 := by
    change 34 + ((LeafDispatch.total l).steps + 11) = _
    omega
  rw [len,← Nat.add_assoc,← Nat.add_assoc,e.steps.execute,evalWithAnswerFn_map,
    run,st.execute,evalWithAnswerFn_map,charge_charge,charge_charge,Nat.zero_add]
  rfl

end Alias29.U2752.Verifier.Leaf
