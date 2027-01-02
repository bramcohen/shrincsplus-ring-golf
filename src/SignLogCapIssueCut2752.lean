import SignLogCapIssuePeel2752
import SignLogCapIssueSegment2752
import SignLogCapResume2752

/-! Discharge cuts before `halt_post` (SignLogInstalledGridOwnerTrace2752, first
section, on bramcohen/w2-installed-grid). A path that ends in a cut or in H, from a
state that reaches no cut, ends in H. The induction carries the arrival at the
current state, so a cut endpoint contradicts the no-cut premise. -/
namespace Alias29.U2752.SignerLog.CapIssue
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
set_option autoImplicit false

variable {h : Hash} {u x : MachineState} {C H : MachineState → Prop}

private theorem drop_cut_at
    (path : Issued.Path h SignerLog.History.im True (fun v => C v ∨ H v) x)
    (here : Arrived u h x) (no : ¬ Reaches u h C) :
    Issued.Path h SignerLog.History.im True H x := by
  induction path with
  | next hp =>
    rcases hp with cut|good
    · exact absurd ⟨_,here,cut⟩ no
    · exact .next good
  | steps run _ ih =>
    exact .steps run (ih (Issued.Path.bind here fun _ e => by
      subst e
      exact .steps run (.next rfl)))
  | hash op _ ih =>
    exact .hash op (ih (Issued.Path.bind here fun _ e => by
      subst e
      exact .hash op (.next rfl)))
  | miss allow op => exact .miss allow op
  | fault allow op ne bad => exact .fault allow op ne bad
  | stop allow op noHash noHalt => exact .stop allow op noHash noHalt

theorem drop_cut (path : Issued.Path h SignerLog.History.im True (fun v => C v ∨ H v) u)
    (no : ¬ Reaches u h C) : Issued.Path h SignerLog.History.im True H u :=
  drop_cut_at path (.next rfl) no

/-- With every H state a successful halt: the given arrival at a halt t is in H. -/
theorem cut_free_post (path : Issued.Path h SignerLog.History.im True (fun v => C v ∨ H v) u)
    (no : ¬ Reaches u h C) (fin : ∀ v, H v → Issued.Halt SignerLog.History.im v)
    {t : MachineState} (reached : Arrived u h t) (halt : Issued.Halt SignerLog.History.im t) :
    H t :=
  Arrived.halt_post reached halt (drop_cut path no) fin

open LogCap (Windows AfterWrite Cut Index Active reenter retryTarget guard_cut slot_more
  resume_steps slot_steps) in
/-- The retry exit at 0x1450 reaches the cut, keeping the endpoint
(retryCut of the trace spec; the steps of `LogCap.retry_cut`). -/
theorem AfterWrite.steps {ready : Index} {i j : ℕ} {s : MachineState}
    (w : Windows SignerLog.History.im) (d : AfterWrite ready i j s) :
    ∃ t n c, Steps SignerLog.History.im s n c t ∧ Cut ready i j t := by
  by_cases more : j < 15
  · have first := slot_more w.slots d.pc d.base (by rw [d.paid]; exact more)
    have run := first.trans (resume_steps w rfl d.base d.hi more d.ix d.paid)
    exact ⟨_,_,_,run,guard_cut d.ok⟩
  · have last : (retryTarget s).pc = 0x136c := if_neg (by rw [d.paid]; omega)
    have off : ¬ Active i j := fun a => more a.1
    exact ⟨_,_,_,slot_steps w.slots d.pc d.base,.inr ⟨off,last⟩⟩

theorem AfterWrite.reaches {ready : Index} {i j : ℕ} {s : MachineState}
    (w : Windows SignerLog.History.im) (d : AfterWrite ready i j s) :
    Reaches s h (Cut ready i j) := by
  obtain ⟨t,_,_,run,cut⟩ := d.steps w
  exact ⟨t,.steps run (.next rfl),cut⟩

#print axioms AfterWrite.steps
#print axioms drop_cut
#print axioms AfterWrite.reaches
#print axioms cut_free_post
end Alias29.U2752.SignerLog.CapIssue
