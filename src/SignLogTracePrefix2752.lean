import Uniform2752TraceImage

/-! Compare actual ordered query traces starting in the same state.
A prefix may stop before any query, even when the machine has a
longer run. Determinism fixes the common part, regardless of the
ordinary-step grouping or any weakening of the two budgets. -/

namespace Alias29.U2752.SignLoop.Counter
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Issued OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
set_option autoImplicit false
set_option maxRecDepth 8000

variable {im : Image} {h : Hash} {s t u : MachineState} {tr xs : List Query}
  {post goal : MachineState → Prop} {b o B O k c j d : Nat} {q : Query}

/-- Two ordinary stretches ending at an ECALL must reach the same state.
Neither stretch can step through the other's stopping instruction. -/
private theorem same_ecall (left : Steps im s k c t) (right : Steps im s j d u)
    (a : fetch im t = some (.base .ECALL)) (z : fetch im u = some (.base .ECALL)) : t = u := by
  induction left generalizing j d with
  | refl =>
    cases right with
    | refl => rfl
    | step hf hs => exact False.elim (ordinaryStep_ne_ecall hs (Option.some.inj (hf.symm.trans a)))
  | step hf hs _ ih =>
    cases right with
    | refl => exact False.elim (ordinaryStep_ne_ecall hs (Option.some.inj (hf.symm.trans z)))
    | step hg ht tail =>
      cases Option.some.inj (hf.symm.trans hg)
      cases Option.some.inj (hs.symm.trans ht)
      exact ih tail a

private def NextCall (im : Image) (h : Hash) (post : MachineState → Prop)
    (s : MachineState) : List Query → Prop
  | [] => post s
  | q :: qs => QueryAt im q s ∧ ∃ b o, TPrefix im h post (writeHash s (h q)) qs b o

private theorem split_at_call (r : TPrefix im h post s tr b o) :
    ∃ t k c, Steps im s k c t ∧ NextCall im h post t tr := by
  induction r with
  | next ok => exact ⟨_,_,_,.refl _,ok⟩
  | steps step _ ih =>
    obtain ⟨_,_,_,tail,rest⟩ := ih
    exact ⟨_,_,_,step.trans tail,rest⟩
  | hash op tail =>
    refine ⟨_,_,_,.refl _,?_⟩
    rw [NextCall]
    exact ⟨op,_,_,tail⟩
  | weaken _ _ _ ih => exact ih

private theorem head_call (r : TPrefix im h post s (q :: tr) b o) :
    ∃ t k c, Steps im s k c t ∧ QueryAt im q t ∧
      ∃ b' o', TPrefix im h post (writeHash t (h q)) tr b' o' := split_at_call r

theorem TPrefix.prefix_of_length (left : TPrefix im h post s tr b o)
    (right : TPrefix im h goal s xs B O) (le : tr.length ≤ xs.length) :
    tr <+: xs := by
  induction tr generalizing s xs b o B O with
  | nil => exact ⟨xs,rfl⟩
  | cons q tr ih =>
    cases xs with
    | nil => simp at le
    | cons q' xs =>
      obtain ⟨t,_,_,a,op,_,_,r⟩ := head_call left
      obtain ⟨u,_,_,z,op',_,_,r'⟩ := head_call right
      have same := same_ecall a z op.op op'.op
      subst u
      have eq := op.input.symm.trans op'.input
      subst q'
      obtain ⟨ys,hy⟩ := ih r r' (by simpa using le)
      exact ⟨ys,congrArg (q :: ·) hy⟩

theorem TPrefix.eq_of_length (left : TPrefix im h post s tr b o)
    (right : TPrefix im h goal s xs B O) (eq : tr.length = xs.length) : tr = xs := by
  obtain ⟨ys,rfl⟩ := left.prefix_of_length right eq.le
  simp only [List.length_append] at eq
  have hy : ys.length = 0 := by omega
  rw [List.length_eq_zero_iff.mp hy,List.append_nil]

/-- A run ending at either HALT cannot stop before a further query
from the same initial state. No comparison between budgets is needed. -/
theorem TEnd.contains {fail : Bool} (done : TEnd im h fail s xs)
    (left : TPrefix im h post s tr b o) : tr <+: xs := by
  induction tr generalizing s xs b o with
  | nil => exact ⟨xs,rfl⟩
  | cons q tr ih =>
    obtain ⟨t,_,_,a,op,_,_,r⟩ := head_call left
    obtain ⟨_,_,right⟩ := done
    cases xs with
    | nil =>
      obtain ⟨u,_,_,z,last⟩ := split_at_call right
      have final : fetch im u = some (.base .ECALL) ∧ u.getReg .x5 = 1#64 := by
        cases fail
        · change Halt im u at last
          exact ⟨last.op,last.mode⟩
        · change HaltOne im u at last
          exact ⟨last.call,last.mode⟩
      have same := same_ecall a z op.op final.1
      subst u
      exact False.elim (absurd (op.mode.symm.trans final.2) (by decide))
    | cons q' xs =>
      obtain ⟨u,_,_,z,op',b',o',r'⟩ := head_call right
      have same := same_ecall a z op.op op'.op
      subst u
      have eq := op.input.symm.trans op'.input
      subst q'
      obtain ⟨ys,hy⟩ := ih (xs := xs) ⟨b',o',r'⟩ r
      exact ⟨ys,congrArg (q :: ·) hy⟩

/-- The actual charge of an interrupted run is bounded by the full
trace, even if the prefix has an arbitrarily weakened budget. -/
theorem TEnd.blocks_le {fail : Bool} (done : TEnd im h fail s xs)
    (run : TPrefix im h post s tr b o) :
    (tr.map Query.blocks).sum ≤ (xs.map Query.blocks).sum := by
  obtain ⟨ys,rfl⟩ := done.contains run
  rw [List.map_append,List.sum_append]
  exact Nat.le_add_right _ _

theorem TEnd.trace_unique {fail fail' : Bool} (left : TEnd im h fail s tr)
    (right : TEnd im h fail' s xs) : tr = xs := by
  obtain ⟨_,_,r⟩ := left
  obtain ⟨_,_,r'⟩ := right
  exact r.eq_of_length r' (Nat.le_antisymm
    (TEnd.contains (fail := fail') ⟨_,_,r'⟩ r).length_le
    (TEnd.contains (fail := fail) ⟨_,_,r⟩ r').length_le)

variable {α : Type} {p : OracleComp HashSpec α}

/-- The simulation itself supplies the machine prefix. -/
theorem Mirror.toTPrefix (m : Mirror im h post s p tr) :
    ∃ b o, TPrefix im h post s tr b o := by
  induction m with
  | done ok => exact ⟨_,_,.next ok⟩
  | steps run _ ih =>
    obtain ⟨_,_,r⟩ := ih
    exact ⟨_,_,.steps run r⟩
  | ask _ op _ ih =>
    obtain ⟨_,_,r⟩ := ih
    exact ⟨_,_,.hash op r⟩

/-- Match a mirror by the number of calls, even at different stopping
predicates. This uses list lengths, not bounds on compressed blocks. -/
theorem TPrefix.eq_calls (run : TPrefix im h post s tr b o)
    (m : Mirror im h goal s p xs) (same : tr.length = xs.length) :
    tr = Uniform2752.Asked.calls h p := by
  obtain ⟨_,_,r⟩ := m.toTPrefix
  exact (run.eq_of_length r same).trans m.calls_eq.symm

/-- Every truncated run agrees with the beginning of a simulation
leading to a HALT. Both successful and rejecting HALTs are covered. -/
theorem TPrefix.prefix_calls {fail : Bool} (run : TPrefix im h post s tr b o)
    (m : Mirror im h (if fail then HaltOne im else Halt im) s p xs) :
    tr <+: Uniform2752.Asked.calls h p := by
  rw [m.calls_eq]
  exact TEnd.contains (fail := fail) m.toTPrefix run

#print axioms TEnd.contains
#print axioms TEnd.blocks_le
#print axioms TEnd.trace_unique
#print axioms TPrefix.eq_calls
#print axioms TPrefix.prefix_calls
#print axioms TPrefix.prefix_of_length
#print axioms TPrefix.eq_of_length
end Alias29.U2752.SignLoop.Counter
