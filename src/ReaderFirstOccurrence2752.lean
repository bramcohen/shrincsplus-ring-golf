import Uniform2754TransportBottomDriverService

/-! Minimal membership isolates the strict prehistory. See ReaderFirstOccurrence2752. -/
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

def past (p : Service sz D) (t : Raw sz Bool) (x : D → Label) (i : ℕ) :=
  ((p.machine t).run x i).1.2

theorem past_next (p : Service sz D) (t : Raw sz Bool) (x : D → Label) (i : ℕ) :
    past p t x i <:+ past p t x (i+1) := by
  unfold past
  rw [PublicRun.run]
  generalize (p.machine t).run x i = state
  rcases state with ⟨⟨a,es⟩,r⟩
  cases a with
  | done => exact List.suffix_refl _
  | ask | sign => exact List.suffix_cons _ _

theorem past_suffix (p : Service sz D) (t : Raw sz Bool) (x : D → Label)
    {i : ℕ} (hi : i ≤ N) : past p t x i <:+ past p t x N := by
  induction N, hi using Nat.le_induction with
  | base => exact List.suffix_refl _
  | succ _ _ ih => exact ih.trans (past_next p t x _)

theorem first_event {e : Event sz} (he : e ∈ past p t x N) :
    ∃ i < N, e ∉ past p t x i ∧ e ∈ past p t x (i+1) := by
  induction N with
  | zero => cases he
  | succ n ih =>
    by_cases old : e ∈ past p t x n
    · obtain ⟨i,hi,b,a⟩ := ih old
      exact ⟨i,Nat.lt_succ_of_lt hi,b,a⟩
    · exact ⟨n,Nat.lt_succ_self n,old,he⟩

theorem cache_event {q : Query} {v : BitVec 256} {es : History sz}
    (hit : cached q es = some v) : Event.read q v ∈ es := by
  induction es with
  | nil => cases hit
  | cons e es ih =>
    cases e with
    | issue => exact List.mem_cons_of_mem _ (ih hit)
    | read j w =>
      rw [cached] at hit
      split at hit
      · rename_i same
        subst j
        cases hit
        exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih hit)

theorem first_ask (ag : ∀ i ≤ N, real pg sk h p t i = (p.machine t).run x i)
    {q : Query} (he : Event.read q (h q) ∈ past p t x N) :
    ∃ i k es r, i < N ∧ (p.machine t).run x i = ((Raw.ask q k,es),r) ∧
      cached q es = none ∧ p.answer es q (PublicRun.visible x r) = h q ∧
      es <:+ past p t x N := by
  obtain ⟨i,hi,b,a⟩ := first_event he
  have sub := past_suffix p t x hi.le
  have truth := cache_true pg sk h p t i q
  rw [ag i hi.le] at truth
  unfold past at a b sub
  rw [PublicRun.run] at a
  rcases state : (p.machine t).run x i with ⟨⟨u,es⟩,r⟩
  rw [state] at a b sub truth
  cases u with
  | done => exact (b a).elim
  | sign m k =>
    simp only [PublicRun.step,Service.machine,Service.next,List.mem_cons] at a
    exact (b (a.resolve_left (by intro eq; cases eq))).elim
  | ask j k =>
    have merge : (p.machine t).merge ((Raw.ask j k,es),r) = r := by
      funext c
      exact Bool.or_false _
    rw [PublicRun.step,merge] at a
    change Event.read q (h q) ∈ Event.read j
      ((cached j es).getD (p.answer es j (PublicRun.visible x r))) :: es at a
    have eq := (List.mem_cons.mp a).resolve_right b
    obtain ⟨addr,val⟩ := Event.read.inj eq
    subst j
    have miss : cached q es = none := by
      cases hc : cached q es with
      | none => rfl
      | some v =>
        have mem := cache_event hc
        rw [truth v hc] at mem
        exact (b mem).elim
    rw [miss] at val
    exact ⟨i,k,es,r,hi,state,miss,val.symm,sub⟩

#print axioms past_next
#print axioms past_suffix
#print axioms first_event
#print axioms cache_event
#print axioms first_ask
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.VerifierRelease
