import SignLogCapIssuePeel2752

/-! The bounded composition of the owner search (trace spec, "Bounded composition for
PaidHalt", on bramcohen/w2-installed-grid). The given nonrejecting path to a successful
halt T is flattened to a step count (`Ticks`). Peeling a nonempty prefix strictly
lowers the count, so the seek / callback recursion needs no separate termination proof.
`search_loop` takes the seek and callback transitions and the exit handling as
premises: a seek from a checkpoint J takes at least one instruction and ends at an exit Q or
an offer O, and a callback from O ends at Q or again at J. -/
namespace Alias29.U2752.SignerLog.CapIssue
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
set_option autoImplicit false

variable {im : Image} {h : Hash} {s u v T : MachineState} {i : Instruction} {q : Query}
    {n k c : ℕ} {P : MachineState → Prop}

/-- Exactly n instructions (ordinary or HASH) from s to T. -/
inductive Ticks (im : Image) (h : Hash) (T : MachineState) : ℕ → MachineState → Prop where
  | done : Ticks im h T 0 T
  | step {s u : MachineState} {i : Instruction} {n : ℕ} (op : fetch im s = some i)
      (st : ordinaryStep s i = some u) (tail : Ticks im h T n u) : Ticks im h T (n+1) s
  | hash {s : MachineState} {q : Query} {n : ℕ} (op : Issued.QueryAt im q s)
      (tail : Ticks im h T n (writeHash s (h q))) : Ticks im h T (n+1) s

theorem Ticks.of_steps (run : Steps im s k c u) (tail : Ticks im h T n u) :
    Ticks im h T (n+k) s := by
  induction run with
  | refl => exact tail
  | step hf hs _ ih => exact .step hf hs (ih tail)

theorem Ticks.of_path (path : Issued.Path h im False (fun x => x = T) s) :
    ∃ n, Ticks im h T n s := by
  induction path with
  | next hp => exact ⟨0,hp ▸ .done⟩
  | steps run _ ih =>
    obtain ⟨n,t⟩ := ih
    exact ⟨_,Ticks.of_steps run t⟩
  | hash op _ ih =>
    obtain ⟨n,t⟩ := ih
    exact ⟨_,.hash op t⟩
  | miss allow => exact allow.elim
  | fault allow => exact allow.elim
  | stop allow => exact allow.elim

theorem Ticks.peel_one (run : Ticks im h T n s) (halt : Issued.Halt im T)
    (op : fetch im s = some i) (st : ordinaryStep s i = some u) :
    ∃ m, n = m+1 ∧ Ticks im h T m u := by
  cases run with
  | done => exact absurd (Option.some.inj (op.symm.trans halt.op)) (ordinaryStep_ne_ecall st)
  | step op' st' tail =>
    rw [op] at op'
    cases Option.some.inj op'
    rw [st] at st'
    cases Option.some.inj st'
    exact ⟨_,rfl,tail⟩
  | hash call _ => exact absurd (Option.some.inj (op.symm.trans call.op)) (ordinaryStep_ne_ecall st)

theorem Ticks.peel_hash (run : Ticks im h T n s) (halt : Issued.Halt im T)
    (call : Issued.QueryAt im q s) : ∃ m, n = m+1 ∧ Ticks im h T m (writeHash s (h q)) := by
  cases run with
  | done => exact absurd (call.mode.symm.trans halt.mode) (by decide)
  | step op' st' _ =>
    exact absurd (Option.some.inj (op'.symm.trans call.op)) (ordinaryStep_ne_ecall st')
  | hash call' tail =>
    have e := call'.input.symm.trans call.input
    subst e
    exact ⟨_,rfl,tail⟩

theorem Ticks.peel_steps (run : Ticks im h T n s) (halt : Issued.Halt im T)
    (pre : Steps im s k c u) : ∃ m, m ≤ n ∧ Ticks im h T m u := by
  induction pre generalizing n with
  | refl => exact ⟨n,le_rfl,run⟩
  | step hf hs _ ih =>
    obtain ⟨m,e,r⟩ := run.peel_one halt hf hs
    obtain ⟨m',le,r'⟩ := ih r
    exact ⟨m',by omega,r'⟩

theorem Ticks.peel (run : Ticks im h T n s) (halt : Issued.Halt im T)
    (pre : Issued.Path h im False (fun x => x = v) s) : ∃ m, m ≤ n ∧ Ticks im h T m v := by
  induction pre generalizing n with
  | next hp => exact ⟨n,le_rfl,hp ▸ run⟩
  | steps run' _ ih =>
    obtain ⟨m,le,r⟩ := run.peel_steps halt run'
    obtain ⟨m',le',r'⟩ := ih r
    exact ⟨m',by omega,r'⟩
  | hash call _ ih =>
    obtain ⟨m,e,r⟩ := run.peel_hash halt call
    obtain ⟨m',le',r'⟩ := ih r
    exact ⟨m',by omega,r'⟩
  | miss allow => exact allow.elim
  | fault allow => exact allow.elim
  | stop allow => exact allow.elim

/-- A nonrejecting prefix from s to v that takes at least one instruction. -/
def Positive (h : Hash) (im : Image) (s v : MachineState) : Prop :=
  (∃ i u, fetch im s = some i ∧ ordinaryStep s i = some u ∧
      Issued.Path h im False (fun x => x = v) u) ∨
    (∃ q, Issued.QueryAt im q s ∧ Issued.Path h im False (fun x => x = v) (writeHash s (h q)))

theorem Positive.path (pos : Positive h im s v) : Issued.Path h im False (fun x => x = v) s := by
  rcases pos with ⟨i,u,op,st,tail⟩|⟨q,call,tail⟩
  · exact .steps (.step op st (.refl u)) tail
  · exact .hash call tail

theorem Positive.lt (pos : Positive h im s v) (run : Ticks im h T n s) (halt : Issued.Halt im T) :
    ∃ m, m < n ∧ Ticks im h T m v := by
  rcases pos with ⟨i,u,op,st,tail⟩|⟨q,call,tail⟩
  · obtain ⟨m,e,r⟩ := run.peel_one halt op st
    obtain ⟨m',le,r'⟩ := r.peel halt tail
    exact ⟨m',by omega,r'⟩
  · obtain ⟨m,e,r⟩ := run.peel_hash halt call
    obtain ⟨m',le,r'⟩ := r.peel halt tail
    exact ⟨m',by omega,r'⟩

/-- Follow a nonrejecting prefix with a rejection-allowed continuation. -/
theorem path_cont (past : Issued.Path h im False (fun x => x = v) s)
    (rest : Issued.Path h im True P v) : Issued.Path h im True P s := by
  induction past with
  | next hp => exact hp ▸ rest
  | steps run _ ih => exact .steps run ih
  | hash op _ ih => exact .hash op ih
  | miss allow => exact allow.elim
  | fault allow => exact allow.elim
  | stop allow => exact allow.elim

section
variable {J O Q : MachineState → Prop}

theorem search_loop_ticks (halt : Issued.Halt im T)
    (seek : ∀ x, J x → Issued.Path h im False (fun y => y = T) x →
      ∃ v, Positive h im x v ∧ (Q v ∨ O v))
    (callback : ∀ v, O v → Issued.Path h im False (fun y => y = T) v →
      ∃ y, Issued.Path h im False (fun z => z = y) v ∧ (Q y ∨ J y))
    (fin : ∀ y, Q y → Issued.Path h im False (fun z => z = T) y → Issued.Path h im True P y) :
    ∀ N x, J x → Issued.Path h im False (fun y => y = T) x → Ticks im h T N x →
      Issued.Path h im True P x := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro x jx arr run
    obtain ⟨v,pos,out⟩ := seek x jx arr
    obtain ⟨m,lt,rv⟩ := pos.lt run halt
    have av := CapIssue.peel pos.path arr halt
    refine path_cont pos.path ?_
    rcases out with qv|ov
    · exact fin v qv av
    · obtain ⟨y,pre,next⟩ := callback v ov av
      obtain ⟨m',le,ry⟩ := rv.peel halt pre
      have ay := CapIssue.peel pre av halt
      refine path_cont pre ?_
      rcases next with qy|jy
      · exact fin y qy ay
      · exact ih m' (by omega) y jy ay ry

/-- The bounded composition: from a checkpoint on the given trace to a successful halt,
the seek / callback recursion gives a path whose endpoints are those of `fin`. -/
theorem search_loop (halt : Issued.Halt im T)
    (seek : ∀ x, J x → Issued.Path h im False (fun y => y = T) x →
      ∃ v, Positive h im x v ∧ (Q v ∨ O v))
    (callback : ∀ v, O v → Issued.Path h im False (fun y => y = T) v →
      ∃ y, Issued.Path h im False (fun z => z = y) v ∧ (Q y ∨ J y))
    (fin : ∀ y, Q y → Issued.Path h im False (fun z => z = T) y → Issued.Path h im True P y)
    (jx : J s) (arr : Issued.Path h im False (fun y => y = T) s) :
    Issued.Path h im True P s := by
  obtain ⟨N,run⟩ := Ticks.of_path arr
  exact search_loop_ticks halt seek callback fin N s jx arr run
end

#print axioms Ticks.of_steps
#print axioms Ticks.of_path
#print axioms Ticks.peel_one
#print axioms Ticks.peel_hash
#print axioms Ticks.peel_steps
#print axioms Ticks.peel
#print axioms Positive.path
#print axioms Positive.lt
#print axioms path_cont
#print axioms search_loop_ticks
#print axioms search_loop
end Alias29.U2752.SignerLog.CapIssue
