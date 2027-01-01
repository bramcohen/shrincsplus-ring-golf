import Uniform2752JoinTails
import Uniform2754Shortage

/-! ReaderShortListsLog2752 §3. Reserve the actual join slack for the
bucket event. The physical coupling, remainder and repeat estimates
and the owner join comparison are explicit inputs. -/
namespace Uniform2752.Reuse.Mask.LogRows
open ShrincsGolfCandidate.Match
open Uniform2752.JoinTails
open Uniform2753.CountScreen.Rates (loss)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

variable {Ω T : Type} [Fintype Ω] [Fintype T]

/-- A uniform padded coupling from a source to an always-fresh tape.
The unused coordinates on either side need not have the same type. -/
structure Coupling (Ω T : Type) (bad : Ω → Prop) (event : T → Prop) where
  Pad : Type
  Rest : Type
  [fp : Fintype Pad]
  [fr : Fintype Rest]
  [np : Nonempty Pad]
  [nr : Nonempty Rest]
  perm : Ω × Pad ≃ T × Rest
  covers : ∀ w, bad w.1 → event (perm w).1

attribute [instance] Coupling.fp Coupling.fr Coupling.np Coupling.nr

theorem Coupling.bound {bad : Ω → Prop} {event : T → Prop} (c : Coupling Ω T bad event) :
    pr bad ≤ pr event := by
  rw [← pr_fst (Ω' := c.Pad), ← pr_fst (Ω' := c.Rest) event]
  rw [← pr_equiv c.perm]
  exact pr_mono c.covers

structure UpperEvents (i : Fin 3) (T : Type) [Fintype T] where
  sites : Finset Site
  draws : (j : sites) → Draw i j.val.1 T
  remainder : T → Prop
  repeats : T → Prop
  rem_le : pr remainder ≤ 1 / 2^87
  rep_le : pr repeats ≤ 1 / 2^91

def UpperEvents.event {i : Fin 3} (e : UpperEvents i T) (overflow : T → Prop) (w : T) :=
  ((∃ j, (e.draws j).short w) ∨ e.remainder w) ∨ (e.repeats w ∨ overflow w)

theorem UpperEvents.bound {i : Fin 3} (e : UpperEvents i T) {overflow : T → Prop}
    (h : pr overflow ≤ 1 / 2^74) :
    pr (e.event overflow) ≤ (loss (i.val + 1) : ℝ) := by
  unfold event
  refine (pr_or _ _).trans ((add_le_add ((pr_or _ _).trans
    (add_le_add (any_short_le e.sites e.draws) e.rem_le))
    ((pr_or _ _).trans (add_le_add e.rep_le h))).trans ?_)
  fin_cases i <;> norm_num [exponent, loss]

open Uniform2754.Shortage (bill bill16 bill32 bill64 profile pairs)

theorem owner_joins (n : ℕ) (hn : n = 16 ∨ n = 32 ∨ n = 64) :
    Uniform2754.Shortage.loss 722181 (profile n) ≤ 39 / 2^36 := by
  have le : Uniform2754.Shortage.loss 722181 (profile n) ≤ bill n :=
    le_add_of_nonneg_right (by positivity : (pairs (profile n) : ℝ) / 2^126 ≥ 0)
  refine le.trans ?_
  rcases hn with rfl | rfl | rfl
  · exact bill16
  · exact bill32.trans (by norm_num)
  · exact bill64.trans (by norm_num)

structure OwnerEvents (T : Type) [Fintype T] where
  width : ℕ
  shape : width = 16 ∨ width = 32 ∨ width = 64
  joins : T → Prop
  repeats : T → Prop
  join_le : pr joins ≤ Uniform2754.Shortage.loss 722181 (profile width)
  rep_le : pr repeats ≤ 1 / 2^91

def OwnerEvents.event (e : OwnerEvents T) (overflow : T → Prop) (w : T) :=
  e.joins w ∨ (e.repeats w ∨ overflow w)

theorem OwnerEvents.bound (e : OwnerEvents T) {overflow : T → Prop}
    (h : pr overflow ≤ 1 / 2^111) : pr (e.event overflow) ≤ (loss 0 : ℝ) := by
  unfold event
  refine (pr_or _ _).trans ((add_le_add (e.join_le.trans (owner_joins e.width e.shape))
    ((pr_or _ _).trans (add_le_add e.rep_le h))).trans ?_)
  norm_num [loss]

end
end Uniform2752.Reuse.Mask.LogRows
