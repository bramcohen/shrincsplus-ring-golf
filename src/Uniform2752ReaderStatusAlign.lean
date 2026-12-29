import Uniform2752ReaderStatusFibres
import ReaderCompletedMaps2752

/-! Recover a common exterior from any placement. Equal laws of
finite records suffice even when their computation depends on the
key. One reference pair supplies the exterior record. -/
namespace Uniform2752.Machine.Completion
open ShrincsGolfCandidate.CodeW OracleComp OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

namespace Align
variable {A E J T : Type} [Fintype E] [Nonempty E] [DecidableEq E]
    [Fintype J] [DecidableEq J] [Fintype T] [DecidableEq T]
    (C : E × J → Type) [∀ i, Fintype (C i)] [∀ i, Nonempty (C i)]
    (x : ∀ e j, C (e,j) → A) {p : ProbComp A} (h : Places C x p)
    (recAt : J → A → T) (j₀ : J)

def record (j : J) (w : Copies C) : T := recAt j (pick C x j w)

abbrev Local := LocalStatus (record C x recAt j₀) (record C x recAt)

def read (i : Copies C) (j : J) (c : Local C x recAt j₀ (i,j)) : A :=
  pick C x j c.val

def SameLaw (p : ProbComp A) (recAt : J → A → T) (j₀ : J) : Prop :=
  ∀ j, ∀ f : T → ℚ, (∀ t, 0 ≤ f t) →
    expectedValue p (fun a => ENNReal.ofReal (f (recAt j a) : ℝ)) =
      expectedValue p (fun a => ENNReal.ofReal (f (recAt j₀ a) : ℝ))

variable (law : SameLaw p recAt j₀)

include h law in
omit [Fintype T] [DecidableEq T] in
theorem aligned : ∃ e : J → Equiv.Perm (Copies C),
    ∀ j w, record C x recAt j (e j w) = record C x recAt j₀ w := by
  suffices step : ∀ j, ∃ e : Equiv.Perm (Copies C),
      ∀ w, record C x recAt j (e w) = record C x recAt j₀ w by
    choose e he using step
    exact ⟨e,he⟩
  intro j
  apply match_law
  intro f nn
  unfold record
  rw [selected_mean C x j₀ (fun a => f (recAt j₀ a)),
      selected_mean C x j (fun a => f (recAt j a)),
      ← h j₀ _ (fun _ => nn _), ← h j _ (fun _ => nn _)]
  exact (law j f nn).symm

include h law in
omit [Fintype T] [DecidableEq T] in
theorem inhabited (ij : Copies C × J) : Nonempty (Local C x recAt j₀ ij) := by
  obtain ⟨e,he⟩ := aligned C x h recAt j₀ law
  exact status_nonempty _ _ e he ij

include h law in
theorem places : Places (Local C x recAt j₀) (read C x recAt j₀) p := by
  obtain ⟨e,he⟩ := aligned C x h recAt j₀ law
  refine status_places _ _ e he (pick C x) ?_
  intro j f nn
  rw [selected_mean]
  exact h j f nn

omit [Fintype T] [DecidableEq T] [Fintype E] [Nonempty E] [DecidableEq E]
  [Fintype J] [DecidableEq J] [∀ i, Fintype (C i)] [∀ i, Nonempty (C i)] in
theorem fixed (i : Copies C) (j : J) (c : Local C x recAt j₀ (i,j)) :
    recAt j (read C x recAt j₀ i j c) = record C x recAt j₀ i :=
  c.property

end Align
end
end Uniform2752.Machine.Completion
