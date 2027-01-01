import ReaderFirstOccurrence2752

/-! The sign transition includes the current grants. See ReaderFirstOccurrence2752. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.VerifierRelease
open ShrincsGolf OracleComp OracleSpec
open _root_.Alias29.Contest
open Uniform2754.Menu (Label)
open Uniform2754.Menu.Transport.QueueSite.Layout
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
noncomputable section
variable {sz : Sizes} {D : Type} {pg : Programs sz} {sk : SecretKey} {h : Hash}
    {p : Service sz D} {t : Raw sz Bool} {x : D → Label} {N : ℕ}

theorem first_issue (ag : ∀ i ≤ N, real pg sk h p t i = (p.machine t).run x i)
    {m : Message} {v : Option (Signature sz)} (he : Event.issue m v ∈ past p t x N) :
    ∃ i k es r, i < N ∧ (p.machine t).run x i = ((Raw.sign m k,es),r) ∧
      p.sign es m (PublicRun.visible x (fun j => r j || p.grant es m j)) = v ∧
      evalWithAnswerFn h (pg .sign (sk,m)) = v ∧ es <:+ past p t x N := by
  obtain ⟨i,hi,b,a⟩ := first_event he
  have sub := past_suffix p t x hi.le
  have step : real pg sk h p t (i+1) = follow pg sk h p (real pg sk h p t i) :=
    walk_step pg sk h p _ i
  have same := congrArg (fun z => z.1.2) (ag (i+1) hi)
  rw [step,ag i hi.le,PublicRun.run] at same
  unfold past at a b sub
  rw [PublicRun.run] at a
  rcases state : (p.machine t).run x i with ⟨⟨u,es⟩,r⟩
  rw [state] at a b sub same
  cases u with
  | done => exact (b a).elim
  | ask q k =>
    simp only [PublicRun.step,Service.machine,Service.next,List.mem_cons] at a
    exact (b (a.resolve_left (by intro eq; cases eq))).elim
  | sign m' k =>
    let ans := p.sign es m' (PublicRun.visible x (fun j => r j || p.grant es m' j))
    change Event.issue m v ∈ Event.issue m' ans :: es at a
    have eq := (List.mem_cons.mp a).resolve_right b
    obtain ⟨addr,val⟩ := Event.issue.inj eq
    subst m'
    change Event.issue m (evalWithAnswerFn h (pg .sign (sk,m))) :: es =
      Event.issue m ans :: es at same
    have honest := (Event.issue.inj (List.cons.inj same).1).2
    exact ⟨i,k,es,r,hi,state,val.symm,honest.trans val.symm,sub⟩

#print axioms first_issue
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.VerifierRelease
