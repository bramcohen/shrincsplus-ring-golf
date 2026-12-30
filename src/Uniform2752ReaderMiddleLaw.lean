import Uniform2752ReaderStepLaw

/-! Apply the blind probe estimate to live middle groups. Groups without
a test need no probe, even when there are no hidden variables. -/
namespace Uniform2754.Compiler.Tape.ReaderService.Account
open Finset Uniform2754.Menu Uniform2754.Menu.Transport
open InputBill (mid)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 10000

variable {W : Type}

def MiddleLaw (s : Finset W) (event : W → Prop) : Prop :=
  ∃ (D : Type) (fd : Fintype D) (de : DecidableEq D),
    letI := fd
    letI := de
    ∃
      (E : D → Finset Label) (q : Probe.Query D) (obs : W → D → Label),
    (∀ i, (E i).card ≤ 24) ∧ Probe.Blind E q ∧
    (∀ w ∈ s, obs w ∈ box E) ∧
    (∀ x ∈ box E, ((s.filter (fun w => obs w = x)).card : ℚ) ≤ s.card * Probe.weight E x) ∧
    (∀ w ∈ s, event w → Probe.hit q (obs w))

theorem middle_count (s : Finset W) (event : W → Prop) (law : MiddleLaw s event) :
    ((s.filter event).card : ℚ) ≤ s.card * Probe.ceiling := by
  obtain ⟨D,fd,de,E,q,obs,small,blind,into,hist,cover⟩ := law
  exact law_count s event obs (box E) (Probe.weight E) (Probe.hit q) Probe.ceiling
    into hist cover (Probe.average E small q blind)

variable [Fintype W] {n : ℕ} (live : W → Prop) (b : W → Fin n → Bid) (hit : W → ℕ → Prop)

theorem middle_steps {T : Fin n → Type} [∀ i, Fintype (T i)]
    (group : ∀ i, W → T i) (active : ∀ i, T i → Prop)
    (funds : ∀ i w, active i (group i w) → live w ∧ mid (b w i))
    (test : ∀ i w, occurs live b hit mid i w → active i (group i w))
    (law : ∀ i t, active i t →
      MiddleLaw (univ.filter (fun w => group i w = t)) (occurs live b hit mid i)) :
    StepBound live b hit mid (fun z => if mid z then Probe.ceiling else 0) := by
  refine grouped_steps live b hit mid _ group
    (fun i t => if active i t then Probe.ceiling else 0) ?_ ?_
  · intro i w
    by_cases h : active i (group i w)
    · obtain ⟨l,m⟩ := funds i w h
      simp [h,l,m]
    · have nn : 0 ≤ Probe.ceiling := by decide +kernel
      rw [if_neg h]
      split_ifs <;> first | exact nn | exact le_rfl
  · intro i t
    dsimp only
    by_cases h : active i t
    · rw [if_pos h]
      exact middle_count _ _ (law i t h)
    · rw [if_neg h, mul_zero]
      have empty : (univ.filter (fun w => group i w = t)).filter
          (occurs live b hit mid i) = ∅ := by
        refine eq_empty_iff_forall_notMem.mpr fun w hw => h ?_
        rw [← (mem_filter.mp (mem_filter.mp hw).1).2]
        exact test i w (mem_filter.mp hw).2
      rw [empty, card_empty, Nat.cast_zero]

end
end Uniform2754.Compiler.Tape.ReaderService.Account
