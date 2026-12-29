import Uniform2752ReaderEmpty

/-! Locate a first read from an annotated history. The suffix after
that entry is exactly the earlier history at the read, so a second
lookup there recovers a strictly earlier index. -/
namespace Uniform2754.Compiler.Tape.ReaderService.ReadLog
open ShrincsGolf
open Uniform2754.Menu (Label)
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false

variable {sz : Sizes} {D : Type}
    (p : Service sz D) (t : Raw sz Bool) (x : D → Label)
    (o : Message → Lookup)

def logAt (i : ℕ) := ((p.machine t).run x i).1.2.map (annotate o)

def Fresh (i : ℕ) (q : Query) : Prop :=
  ∃ k es r, (p.machine t).run x i = ((.ask q k, es), r) ∧ cached q es = none

def response (i : ℕ) (q : Query) : BitVec 256 :=
  let z := (p.machine t).run x i
  p.answer z.1.2 q (PublicRun.visible x z.2)

def Missing (q : Query) (es : List (Entry sz)) : Prop :=
  ∀ v, Entry.read q v ∉ es

theorem cache (q : Query) (es : History sz) :
    Missing q (es.map (annotate o)) ↔ cached q es = none := by
  induction es with
  | nil => simp [Missing, cached]
  | cons e es ih =>
    cases e with
    | issue => simpa [Missing, annotate, cached] using ih
    | read r v =>
      by_cases h : r = q
      · subst r
        simp [Missing, annotate, cached]
        exact ⟨v, fun e => (e rfl).elim⟩
      · simpa [Missing, annotate, cached, h, Ne.symm h] using ih

theorem locate (q : Query) (w : BitVec 256) (tail : List (Entry sz))
    (fresh : Missing q tail) (n : ℕ) (pre : List (Entry sz))
    (eq : logAt p t x o n = pre ++ .read q w :: tail) :
    ∃ i < n, Fresh p t x i q ∧ logAt p t x o i = tail ∧ response p t x i q = w := by
  induction n generalizing pre with
  | zero =>
    change [] = _ at eq
    simp at eq
  | succ n ih =>
    have prev (pre' : List (Entry sz)) (e : logAt p t x o n = pre' ++ .read q w :: tail) :
        ∃ i < n+1, Fresh p t x i q ∧ logAt p t x o i = tail ∧ response p t x i q = w := by
      obtain ⟨i,hi,h⟩ := ih pre' e
      exact ⟨i, by omega, h⟩
    unfold logAt at eq
    rw [PublicRun.run] at eq
    generalize hz : (p.machine t).run x n = z at eq
    rcases z with ⟨⟨b,es⟩,r⟩
    cases b with
    | done => exact prev pre (by unfold logAt; rw [hz]; exact eq)
    | sign m k =>
      cases pre with
      | nil => simp [PublicRun.step, Service.machine, Service.next, annotate] at eq
      | cons a pre =>
        exact prev pre (by unfold logAt; rw [hz]; exact (List.cons.inj eq).2)
    | ask j k =>
      cases pre with
      | cons a pre =>
        exact prev pre (by unfold logAt; rw [hz]; exact (List.cons.inj eq).2)
      | nil =>
        have merge : (p.machine t).merge ((.ask j k,es),r) = r := by
          funext a
          simp [PublicRun.merge, Service.machine, Service.offer]
        rw [PublicRun.step, merge] at eq
        simp only [Service.machine, Service.next, List.map_cons,
          annotate, List.nil_append, List.cons.injEq, Entry.read.injEq] at eq
        obtain ⟨⟨eqj, hw⟩, eqtail⟩ := eq
        subst q tail
        have h := (cache o j es).mp fresh
        refine ⟨n, Nat.lt_succ_self _, ⟨k,es,r,hz,h⟩, ?_, ?_⟩
        · unfold logAt
          rw [hz]
        · unfold response
          rw [hz]
          rw [h] at hw
          exact hw

end
end Uniform2754.Compiler.Tape.ReaderService.ReadLog
