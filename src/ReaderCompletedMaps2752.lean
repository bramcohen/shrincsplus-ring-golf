import ReaderCompletion2752
import ReaderMatch2752
import ReaderReplica2752

/-! ReaderCompletion2752. Construct both index maps from the single-pair
placement law and a fibrewise exchange. The reference pair only chooses
the indexing of the base replica. -/
namespace Uniform2752.Machine.Completion
open ShrincsGolfCandidate.CodeW
open OracleComp OracleComp.EvalDist
open scoped Classical ENNReal
noncomputable section
set_option autoImplicit false

variable {A E J : Type} [Fintype E] [Nonempty E] [DecidableEq E] [DecidableEq J]
    [Fintype J] (C : E × J → Type) [∀ i, Fintype (C i)] [∀ i, Nonempty (C i)]
    (x : ∀ e j, C (e,j) → A) {p : ProbComp A}

/-- Only the average over the original exterior and the single selected
kernel is needed. In particular, no equality conditional on e is required. -/
def Places (p : ProbComp A) : Prop :=
  ∀ j, ∀ f : A → ℚ, (∀ a, 0 ≤ f a) →
    expectedValue p (fun a => ENNReal.ofReal (f a : ℝ)) =
      ENNReal.ofReal (umean E (fun e => umean (C (e,j)) (fun c => f (x e j c))) : ℝ)

variable (h : Places C x p)

def base (h : Places C x p) (j : J) : Replica p where
  I := Copies C
  out := pick C x j
  mean f nn := by rw [selected_mean]; exact h j f nn

include h in
theorem source_exists (j₀ : J) :
    ∃ e : Equiv.Perm (Copies C × J), ∀ z, (e z).2 = z.2 ∧
      (base C x h j₀).out (e z).1 = pick C x z.2 z.1 := by
  apply match_grid (pick C x) j₀
  exact fun j f nn => ((base C x h j).mean f nn).symm.trans ((base C x h j₀).mean f nn)

def src (h : Places C x p) (j₀ : J) : Equiv.Perm (Copies C × J) :=
  Classical.choose (source_exists C x h j₀)

theorem src_spec (h : Places C x p) (j₀ : J) (z : Copies C × J) :
    (src C x h j₀ z).2 = z.2 ∧
      (base C x h j₀).out (src C x h j₀ z).1 = x z.1.1 z.2 (z.1.2 (z.1.1,z.2)) :=
  Classical.choose_spec (source_exists C x h j₀) z

variable (step : ∀ e j, C (e,j) → C (e,j))

def dst (h : Places C x p) (j₀ : J) (z : Copies C × J) :=
  src C x h j₀ (moved C step z)

theorem dst_injective (h : Places C x p) (j₀ : J)
    (inj : ∀ e j, Function.Injective (step e j)) :
    Function.Injective (dst C x step h j₀) :=
  (src C x h j₀).injective.comp (moved_injective C step inj)

theorem dst_spec (h : Places C x p) (j₀ : J) (z : Copies C × J) :
    (dst C x step h j₀ z).2 = z.2 ∧ (base C x h j₀).out (dst C x step h j₀ z).1 =
      x z.1.1 z.2 (step z.1.1 z.2 (z.1.2 (z.1.1,z.2))) := by
  have hs := src_spec C x h j₀ (moved C step z)
  exact ⟨hs.1, hs.2.trans (pick_moved C step x z)⟩

/-- A local status shared across all pairs and completions determines
the usability predicate on the completed grid. -/
theorem factor (h : Places C x p) (j₀ : J) (good : J → A → Prop) (keep : E → Prop)
    (stable : ∀ e j c, good j (x e j c) ↔ keep e) (z : Copies C × J) :
    good (src C x h j₀ z).2 ((base C x h j₀).out (src C x h j₀ z).1) ↔ keep z.1.1 := by
  obtain ⟨hj, hc⟩ := src_spec C x h j₀ z
  rw [hj, hc, stable]

#print axioms source_exists
#print axioms src_spec
#print axioms dst_spec
#print axioms dst_injective
#print axioms factor
end
end Uniform2752.Machine.Completion
