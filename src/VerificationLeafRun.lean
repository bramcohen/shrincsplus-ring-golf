import VerificationLeafEdit

/-! The same two instruction paths supply the verifier stage for
arbitrary answers and a simulation against the leaf's oracle calls. -/

namespace Alias29.U2752.LeafDispatch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Wire (mkQuery)
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open VerifyPlan (candidate)
set_option autoImplicit false
set_option maxRecDepth 4000

open VerifyStages

structure Ready (im : Image) (s : MachineState) (p : Packet) : Prop where
  site : CodeAt im s.pc code
  ports : Ports s
  layer : s.getReg .x8 = BitVec.ofNat 64 p.layer.val
  contents : Block s p.input

structure Output (s t : MachineState) (a : Answer) : Prop where
  pc : t.pc = s.pc + 56#64
  answer : Reply t a
  frame : Frame s t

def ordinary (i : Fin 4) := if candidate.doubled i then 12 else 4

def Packet.next (p : Packet) (a : Answer) : OracleComp HashSpec Answer :=
  if candidate.doubled p.layer then hQuery (mkQuery 1 le_rfl (p.again a)) else pure a

def Packet.run (p : Packet) : OracleComp HashSpec Answer :=
  hQuery (mkQuery 1 le_rfl p.input) >>= p.next

variable {im : Image} {s : MachineState} {p : Packet}

theorem Ready.first (r : Ready im s p) : fetch im s = some (.base .ECALL) :=
  (CodeAt.fetch_at r.site 0 0x73 rfl s (by simp)).trans rfl

theorem Ready.path (r : Ready im s p) (a : Answer) :
    if candidate.doubled p.layer then
      ∃ u, Steps im (writeHash s a) 12 12 u ∧ fetch im u = some (.base .ECALL) ∧
        u.getReg .x5 = 0 ∧ hashArgumentsValid u = true ∧
        hashInput u = mkQuery 1 le_rfl (p.again a) ∧ ∀ b, Output s (writeHash u b) b
    else ∃ t, Steps im (writeHash s a) 4 4 t ∧ Output s t a := by
  let t := after s s.pc p a
  have jump : Steps im (writeHash s a) 4 4 t :=
    branch (i := p.layer) r.site rfl r.layer
  have next : t.pc = if candidate.doubled p.layer then s.pc + 20#64 else s.pc + 56#64 := rfl
  have f : Frame s t := keep r.ports a p
  have h : Saved p a t := saved r.ports r.contents a
  split
  · rename_i dbl
    rw [if_pos dbl] at next
    let u := edited t s.pc
    have f' : Frame s u := f.trans (edit_frame h.ports.src)
    have ru := r.ports.after f'
    refine ⟨u, jump.trans (edit_steps r.site next h.ports.src),
      (CodeAt.fetch_at r.site 13 0x73 rfl u rfl).trans rfl, ru.mode, ru.valid, ru.query h.block, ?_⟩
    intro b
    refine ⟨?_, ru.reply b, f'.trans (ru.frame b)⟩
    change s.pc + 52#64 + 4#64 = _
    rw [BitVec.add_assoc]
    rfl
  · rename_i once
    rw [if_neg once] at next
    exact ⟨t, jump, next, h.reply, f⟩

theorem Ready.segment (r : Ready im s p) :
    Segment im (fun t => ∃ a, Output s t a) s (candidate.leaf p.layer) (ordinary p.layer) := by
  have h : Segment im (fun t => ∃ a, Output s t a) s
      ((hashInput s).blocks + (if candidate.doubled p.layer then 1 else 0)) (ordinary p.layer) := by
    refine .hash r.first r.ports.mode r.ports.valid ?_
    intro a
    have path := r.path a
    unfold ordinary
    split
    · rename_i dbl
      rw [if_pos dbl] at path
      obtain ⟨u, steps, op, mode, args, q, done⟩ := path
      have tail : Segment im (fun t => ∃ b, Output s t b) u ((hashInput u).blocks + 0) 0 :=
        .hash op mode args fun b => .next ⟨b,done b⟩
      rw [q] at tail
      exact .steps steps tail
    · rename_i one
      rw [if_neg one] at path
      obtain ⟨t, steps, out⟩ := path
      exact .steps steps (.next ⟨a,out⟩)
  rw [r.ports.query r.contents] at h
  unfold VerifyPlan.leaf
  cases e : candidate.doubled p.layer <;> rw [e] at h <;> exact h

/-- Enter at the first HASH. The caller supplies the eight words and
may use the final answer to construct the node for the path. -/
def stage (im : Image) (i : Fin 4) : Stage im
    (fun s => ∃ p, p.layer = i ∧ Ready im s p)
    (fun t => ∃ s p a, p.layer = i ∧ Ready im s p ∧ Output s t a) (candidate.leaf i) where
  blocks := candidate.leaf i
  ordinary := ordinary i
  fits := le_rfl
  run := by
    rintro s ⟨p,rfl,r⟩
    exact r.segment.bind (b' := 0) (o' := 0) (fun _ h =>
      let ⟨a,out⟩ := h
      .next ⟨s,p,a,rfl,r,out⟩)

def rest (i : Fin 4) : ExecCost :=
  if candidate.doubled i then ⟨13,12 + ORACLE_QUERY_RISCV_CYCLES,1,1⟩ else ⟨4,4,0,0⟩

def total (i : Fin 4) : ExecCost :=
  ⟨ordinary i + candidate.leaf i, ordinary i + ORACLE_QUERY_RISCV_CYCLES * candidate.leaf i,
    candidate.leaf i, candidate.leaf i⟩

theorem Ready.suffix (r : Ready im s p) (a : Answer) :
    SimRun im (writeHash s a) (p.next a) (rest p.layer).steps
      (fun t b c => Output s t b ∧ c = rest p.layer) := by
  have path := r.path a
  unfold Packet.next rest
  split
  · rename_i dbl
    rw [if_pos dbl] at path
    obtain ⟨u, steps, op, mode, args, q, done⟩ := path
    have h := SimRun.steps_then steps (SimRun.of_hash op mode args q)
    refine h.conseq le_rfl ?_
    rintro t b c ⟨d, ⟨rfl,rfl⟩, _, rfl⟩ _
    exact ⟨done b, rfl⟩
  · rename_i one
    rw [if_neg one] at path
    obtain ⟨t, steps, out⟩ := path
    refine (SimRun.of_steps_val a steps).conseq le_rfl ?_
    rintro u b c ⟨rfl,rfl,rfl⟩ _
    exact ⟨out, rfl⟩

theorem Ready.sim (r : Ready im s p) :
    SimRun im s p.run (total p.layer).steps (fun t a c => Output s t a ∧ c = total p.layer) := by
  have h := SimRun.of_hash r.first r.ports.mode r.ports.valid (r.ports.query r.contents)
  have paired := SimRun.bind (ideal₂ := p.next) (m₂ := (rest p.layer).steps)
    (P₂ := fun _ _ _ t b c => Output s t b ∧ c = rest p.layer) h
    (by rintro _ a _ ⟨rfl,rfl⟩ _; exact r.suffix a)
  refine paired.conseq ?_ ?_
  · unfold total ordinary rest VerifyPlan.leaf
    cases candidate.doubled p.layer <;> exact le_rfl
  · rintro t a c ⟨u,b,c₁,c₂, ⟨_,rfl⟩, _, ⟨out,rfl⟩, _, rfl⟩ _
    refine ⟨out, ?_⟩
    unfold total ordinary rest VerifyPlan.leaf
    cases candidate.doubled p.layer <;> rfl

theorem cost : (∀ i : Fin 4, (total i).steps = if i = 0 ∨ i = 3 then 5 else 14) ∧
    (∀ i : Fin 4, (total i).cycles = if i = 0 ∨ i = 3 then 134 else 272) ∧
    (∑ i : Fin 4, (total i).blocks) = 6 ∧ (∑ i : Fin 4, ordinary i) = 32 := by
  decide +kernel

#print axioms Ready.path
#print axioms Ready.segment
#print axioms stage
#print axioms Ready.sim
#print axioms cost
end Alias29.U2752.LeafDispatch

-- rss41002
