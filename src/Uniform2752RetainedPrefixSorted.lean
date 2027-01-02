import Uniform2752RetainedPrefixChain
import Uniform2752RetainedPrefixOrder

/-! At the same date inspect point observations before continuations,
then the fresh arrivals. Ties within a class are immaterial. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Prefix
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

def priority (a : Interval) : ℕ :=
  3*a.start + if a.start = a.finish then 0 else if a.continued then 1 else 2

theorem earlier_priority {a b : Interval} (h : a.start < b.start) :
    priority a < priority b := by
  unfold priority
  split_ifs <;> omega

theorem preceding_priority {a b : Interval} (span : a.start ≤ a.finish)
    (h : preceding a b) : priority a < priority b := by
  by_cases lt : a.start < b.start
  · exact earlier_priority lt
  unfold preceding at h
  have eq : a.start = a.finish := by omega
  have ne : b.start ≠ b.finish := by omega
  unfold priority
  rw [if_pos eq,if_neg ne]
  split <;> omega

variable {I X : Type} {q u n : ℕ} (o : Fin u) (B : Finset (Fin q))
    (p : X → Interval) (pick : X → I → Fin q) (D : Finset I)

structure ScheduleFacts : Prop where
  span : ∀ x, (p x).start ≤ (p x).finish
  stop : ∀ x, (p x).finish ≤ 45
  apart : ∀ i ∈ D, ∀ x y, x ≠ y → pick x i = pick y i →
    preceding (p x) (p y) ∨ preceding (p y) (p x)
  positive : ∀ i ∈ D, ∀ x, (p x).continued = false → 0 < (p x).start
  link : ∀ i ∈ D, ∀ x, (p x).continued = true →
    ((p x).start = 0 ∧ (p x).src = o.val ∧ pick x i ∈ B ∧
      ∀ y, (p y).finish ≠ 0 ∨ pick y i ≠ pick x i) ∨
    ∃ y, pick y i = pick x i ∧ (p y).finish = (p x).start ∧
      (p y).dst = (p x).src ∧ (p x).start < (p x).finish
  fixed : ∀ x, (p x).continued = true → ∀ i ∈ D, ∀ j ∈ D,
    (∀ y, priority (p y) < priority (p x) → pick y j = pick y i) → pick x j = pick x i
  inside : ∀ x, (p x).continued = false → ∀ j ∈ D, pick x j ∈ B →
    ∃ y, priority (p y) < priority (p x) ∧ pick y j = pick x j

theorem sorted_chain (e : Fin n ≃ X)
    (sorted : Monotone (fun r => priority (p (e r))))
    (h : ScheduleFacts o B p pick D) : Chain o B p pick e D := by
  have before (y : X) (t : Fin n) (lt : priority (p y) < priority (p (e t))) :
      e.symm y < t := by
    by_contra! le
    have l : priority (p (e t)) ≤ priority (p (e (e.symm y))) := sorted le
    simp only [e.apply_symm_apply] at l
    exact lt.not_ge l
  have past (i : I) (hi : i ∈ D) (r t : Fin n) (hr : r < t)
      (eq : pick (e r) i = pick (e t) i) : preceding (p (e r)) (p (e t)) :=
    (h.apart i hi _ _ (e.injective.ne hr.ne) eq).resolve_right fun rev =>
      (preceding_priority (h.span _) rev).not_ge (sorted hr.le)
  refine ⟨fun t => h.span _,fun t => h.stop _,past,fun i hi t => h.positive i hi _,?_,?_,?_⟩
  · intro i hi t ht
    rcases h.link i hi _ ht with ⟨zero,site,mem,avoid⟩|⟨y,eq,meet,site,dur⟩
    · refine Or.inl ⟨zero,site,mem,?_⟩
      intro r hr eq
      have gap := past i hi r t hr eq
      unfold preceding at gap
      exact ((avoid (e r)).resolve_right (fun ne => ne eq)) (by omega)
    · have lt := preceding_priority (h.span y) (b := p (e t)) (Or.inr ⟨meet,ht,dur⟩)
      refine Or.inr ⟨e.symm y,before y t lt,?_⟩
      simp only [e.apply_symm_apply]
      exact ⟨eq,meet,site⟩
  · intro t ht i hi j hj agree
    apply h.fixed _ ht i hi j hj
    intro y lt
    simpa only [e.apply_symm_apply] using agree _ (before y t lt)
  · intro t ht i hi mem
    obtain ⟨y,lt,eq⟩ := h.inside _ ht i hi mem
    exact ⟨e.symm y,before y t lt,by simp only [e.apply_symm_apply];exact eq⟩

#print axioms sorted_chain
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Prefix
