import Uniform2752FailureMask
import Uniform2752FreshVisitAvg2

/-! Direct local row bounds on the full table used by the comparison frame. -/
namespace Uniform2752.GiveUp.DirectAverage
open ShrincsGolf OracleComp OracleComp.EvalDist RiscvZkvm.Rv64
open Alias29.Contest Alias29.Contest.SaltWire Alias29.SignRetry
open Alias29.Shortage (Ans)
open Short2755.Primary.RootGame.Alias29.External.Experiment (Placement)
open Uniform2754.Calls.Digest (Stage)
open Uniform2752.Loop (History)
open Uniform2752.FreshRetry (sumShare ceiling)
open Uniform2752.CarryPath (share)
open ShrincsGolfCandidate.Match Finset
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 10000

variable {D : Finset Query} {J : Type} [Fintype J] [DecidableEq J]

theorem block {B : (D → Ans) → Prop} {r : ℝ} (p : Placement D J)
    (h : ∀ x, pr (fun v => B (p.install x v)) ≤ r) : pr B ≤ r := by
  let e : Equiv.Perm ((D → Ans) × (J → Ans)) :=
    ⟨p.exchange,p.exchange,p.involutive,p.involutive⟩
  rw [← pr_fst (Ω' := J → Ans), ← pr_equiv e]
  apply pr_prod_le
  intro x
  exact h x

theorem localRow {i : Fin 4} {B : (D → Ans) → Prop} (p : Placement D J)
    (row : ∀ x, Reuse.Mask.Local i.val J (fun v => B (p.install x v))) :
    pr B ≤ (share i.val : ℝ) :=
  block p fun x => (row x).bound i.isLt

structure Four (E : (D → Ans) → Prop) where
  bad : Fin 4 → (D → Ans) → Prop
  cover : ∀ w, E w → bad 0 w ∨ bad 1 w ∨ bad 2 w ∨ bad 3 w
  bound : ∀ i, pr (bad i) ≤ (share i.val : ℝ)

theorem Four.le {E : (D → Ans) → Prop} (a : Four E) : pr E ≤ (sumShare : ℝ) := by
  refine (pr_mono a.cover).trans ?_
  unfold sumShare
  push_cast
  refine (pr_or _ _).trans (add_le_add (a.bound 0) ?_)
  refine (pr_or _ _).trans (add_le_add (a.bound 1) ?_)
  exact (pr_or _ _).trans (add_le_add (a.bound 2) (a.bound 3))

variable {Pl Ω : Type} [Fintype Ω] [Nonempty Ω]

theorem average (S : BitVec 256 → Option Pl) (used : Pl → Prop)
    (E : BitVec 256 × Ω → Prop)
    (select : ∀ a w, E (a,w) → ∃ p, S a = some p)
    (fresh : ∀ a p, S a = some p → ¬ used p → pr (fun w => E (a,w)) ≤ (sumShare : ℝ)) :
    pr E ≤ pr (fun a => ∃ p, S a = some p) * (sumShare : ℝ) +
      pr (fun a => ∃ p, S a = some p ∧ used p) := by
  have pos : (0 : ℝ) ≤ sumShare := Rat.cast_nonneg.mpr FreshRetry.sumShare_bounds.1
  unfold pr
  rw [ex_prod, expect_mul, ← expect_add_distrib]
  refine ex_le_ex fun a => ?_
  change pr (fun w => E (a,w)) ≤ _
  by_cases h : ∃ s, S a = some s ∧ used s
  · obtain ⟨s,e,w⟩ := h
    rw [if_pos (show ∃ s, S a = some s from ⟨s,e⟩), one_mul,
      if_pos (show ∃ s, S a = some s ∧ used s by exact ⟨s,e,w⟩)]
    exact le_add_of_nonneg_of_le pos (pr_le_one _)
  rw [if_neg h,add_zero]
  by_cases hs : ∃ s, S a = some s
  · rw [if_pos hs,one_mul]
    obtain ⟨s,e⟩ := hs
    exact fresh a s e fun used => h ⟨s,e,used⟩
  rw [if_neg hs,zero_mul]
  have none (w : Ω) : ¬ E (a,w) := fun e => hs (select a w e)
  simp [pr,none]

section Scalar
open Uniform2752.FreshRetry (retry)
variable (S : BitVec 256 → Option Pl) (used : Pl → Prop)
    (failed : BitVec 256 → Pl → Ω → Prop)

theorem average_le
    (fresh : ∀ a p, S a = some p → ¬ used p → pr (failed a p) ≤ (sumShare : ℝ)) :
    pr (retry S failed) ≤ pr (fun a => ∃ p, S a = some p) * (sumShare : ℝ) +
      pr (fun a => ∃ p, S a = some p ∧ used p) := by
  refine average S used _ ?_ ?_
  · rintro a w ⟨p,e,_⟩
    exact ⟨p,e⟩
  intro a p hit free
  refine (pr_mono ?_).trans (fresh a p hit free)
  rintro w ⟨q,e,h⟩
  have eq : q = p := Option.some.inj (e.symm.trans hit)
  subst q
  exact h

variable {j : ℕ}
    (accepted : pr (fun a => ∃ p, S a = some p) ≤ ((1320465/10^11 : ℚ) : ℝ))
    (reuse : pr (fun a => ∃ p, S a = some p ∧ used p) ≤
      ((j * (683/10^16) : ℚ) : ℝ))

include accepted reuse in
theorem retry_le
    (fresh : ∀ a p, S a = some p → ¬ used p → pr (failed a p) ≤ (sumShare : ℝ)) :
    pr (retry S failed) ≤ (ceiling j : ℝ) := by
  refine (average_le S used failed fresh).trans ?_
  rw [ceiling, Rat.cast_add, Rat.cast_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right accepted
    (Rat.cast_nonneg.mpr FreshRetry.sumShare_bounds.1)) reuse

include accepted reuse in
theorem frame_le {H : Type} (frame : BitVec 256 × Ω → Decision H)
    (selected : ∀ a w, retried (frame (a,w)) = 1 → ∃ p, S a = some p)
    (fresh : ∀ a p, S a = some p → ¬ used p →
      pr (fun w => retried (frame (a,w)) = 1) ≤ (sumShare : ℝ)) :
    (𝔼 o, retried (frame o)) ≤ ceiling j := by
  apply (Rat.cast_le (K := ℝ)).mp
  rw [Avg2.mean_eq_pr]
  let failed := fun a (_ : Pl) w => retried (frame (a,w)) = 1
  refine (pr_mono ?_).trans (retry_le S used failed accepted reuse fresh)
  rintro ⟨a,w⟩ h
  obtain ⟨p,hp⟩ := selected a w h
  exact ⟨p,hp,h⟩
end Scalar

variable {Out : Type} {s : MachineState} {mark : Digest.Mark}
  {visit : Salt → BitVec 256 → Digest.Place → OracleComp HashSpec (Stage ⊕ Out)}
  {lost : OracleComp HashSpec Bool} {base : Set D} {foot : Digest.Place → Stage → Set D}

theorem fresh
    (rows : ∀ (n k : ℕ) (fs : History Digest.Place) (x : RetryPrefix.Env D (2^25)),
      ReadyStrong s mark visit (fun x => evalWithAnswerFn (extend D ∅ x.1) lost = false)
        (n+1) (k+1) fs x →
      ∀ a p, Digest.select mark fs a = some p → ¬ Digest.used fs p →
        Nonempty (Four (D := D) fun w =>
          retried (Refresh.frame (job mark visit) s n fs (lockedRun s base foot fs) x (a,w)) = 1)) :
    Avg2.FreshVisitAvg s mark visit lost base foot ceiling := by
  intro n k fs x hr
  let frame := fun o : BitVec 256 × (D → BitVec 256) =>
    Refresh.frame (job mark visit) s n fs (lockedRun s base foot fs) x o
  have selected (a : BitVec 256) (w : D → BitVec 256) (h : retried (frame (a,w)) = 1) :
      ∃ p, Digest.select mark fs a = some p := by
    cases e : Digest.select mark fs a with
    | some p => exact ⟨p,rfl⟩
    | none =>
      exfalso
      simp only [frame,Refresh.frame,Refresh.attempt,Refresh.current,job,e] at h
      simp [retried] at h
  refine frame_le (Digest.select mark fs) (Digest.used fs)
    (Digest.acceptance_le mark fs) (Digest.reuse_le mark fs) frame selected ?_
  intro a p hit unused
  obtain ⟨four⟩ := rows n k fs x hr a p hit unused
  exact four.le

end
end Uniform2752.GiveUp.DirectAverage
