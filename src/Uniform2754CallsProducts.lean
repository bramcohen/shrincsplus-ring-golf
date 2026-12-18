import Uniform2754CallsFill

/-! Elementary coordinate rearrangements for independent function spaces.
Keep these parametric so Lean never evaluates large concrete enumerations. -/
namespace Uniform2754.Calls
open ShrincsGolfCandidate.Match Finset BigOperators
noncomputable section
set_option maxHeartbeats 300000

namespace Fair
variable {A B C D V : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]

theorem equiv (e : A ≃ B) : Fair e := fun F => ex_equiv e F

theorem unit : Fair (fun x : A => ((),x)) := by
  intro F
  conv_rhs => rw [ex_prod]
  simp

theorem atZero [Nonempty A] {n : ℕ} : Fair (fun f : Fin (n+1) → A => f 0) := by
  intro F
  rw [←ex_equiv (Fin.consEquiv fun _ : Fin (n+1) => A),ex_prod]
  simp [Fin.consEquiv]

theorem interleave : Fair (fun p : (A × B) × (C × D) => ((p.1.1,p.2.1),(p.1.2,p.2.2))) :=
  equiv (show (A × B) × (C × D) ≃ (A × C) × (B × D) from
    ⟨fun p => ((p.1.1,p.2.1),(p.1.2,p.2.2)),fun p => ((p.1.1,p.2.1),(p.1.2,p.2.2)),fun _ => rfl,fun _ => rfl⟩)

theorem cross {X Y : Type} [Fintype X] [Fintype Y]
    {f : A × C → X} {g : B × D → Y} (h : Fair f) (k : Fair g) :
    Fair (fun p : (A × B) × (C × D) => (f (p.1.1,p.2.1),g (p.1.2,p.2.2))) :=
  interleave.comp (h.prod k)

variable {I J : Type} [Fintype V] [DecidableEq V] [Nonempty V]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

theorem attach {f : A × B → C} (h : Fair f) (key : A → I ↪ J)
    {value : D → I → V} (k : Fair value) :
    Fair (fun p : (A × D) × (B × (J → V)) =>
      (f (p.1.1,p.2.1),fill (key p.1.1) (value p.1.2) p.2.2)) :=
  interleave.comp (pair h (g:=fun (p : A × B) (q : D × (J → V)) => fill (key p.1) (value q.1) q.2)
    (fun p => column (key p.1) k))

theorem half {f : A → B} (h : Fair f) (key : A → I ↪ J)
    {value : D → I → V} (k : Fair value) :
    Fair (fun p : (A × D) × (J → V) =>
      (f p.1.1,fill (key p.1.1) (value p.1.2) p.2)) :=
  (equiv (Equiv.prodAssoc A D (J → V))).comp
    (pair h (g:=fun a (q : D × (J → V)) => fill (key a) (value q.1) q.2) (fun a => column (key a) k))

/-- Change enumeration instances at a boundary without imposing any
order on the finite sets. -/
theorem reindex {X Y : Type} {a c : Fintype X} {b d : Fintype Y}
    {f : X → Y} (h : @Fair X Y a b f) : @Fair X Y c d f := by
  have e : a = c := Subsingleton.elim _ _
  have g : b = d := Subsingleton.elim _ _
  subst c d
  exact h

#print axioms attach
end Fair
end
end Uniform2754.Calls
