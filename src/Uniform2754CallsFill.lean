import Uniform2754CallsBind

/-! Extend finite columns of examined answers to full independent pair
functions. Cells outside the selected injections are mathematical fillers
and are never charged as physical calls. -/
namespace Uniform2754.Calls
open ShrincsGolfCandidate.Match Finset BigOperators
noncomputable section
open scoped Classical
set_option maxHeartbeats 350000

def Fair {A B : Type} [Fintype A] [Fintype B] (f : A → B) : Prop :=
  ∀ F : B → ℝ, (𝔼 a, F (f a)) = 𝔼 b, F b

namespace Fair
variable {A B C D V I J : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]

theorem comp {f : A → B} {g : B → C} (h : Fair f) (k : Fair g) :
    Fair (g ∘ f) := fun F => (h (F ∘ g)).trans (k F)

theorem pair {f : A → B} {g : A → C → D} (h : Fair f) (k : ∀ a, Fair (g a)) :
    Fair (fun p : A × C => (f p.1,g p.1 p.2)) := by
  intro F
  rw [ex_prod,ex_prod]
  refine Eq.trans ?_ (h (fun b => 𝔼 d, F (b,d)))
  exact expect_congr rfl fun a _ => k a (fun d => F (f a,d))

theorem prod {f : A → B} {g : C → D} (h : Fair f) (k : Fair g) :
    Fair (Prod.map f g) := pair h (g:=fun _ => g) (fun _ => k)

section
variable [Fintype V] [Nonempty V] [DecidableEq V]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

theorem restrict (e : I ↪ J) : Fair (fun h : J → V => h ∘ e) :=
  fun F => ex_pull id (fun _ => by simp [filter_eq']) _ e.injective F

end
variable (e : I ↪ J)

def pick (j : J) : I ⊕ J :=
  if h : ∃ i, e i = j then .inl h.choose else .inr j

theorem hit (i : I) : pick e (e i) = .inl i := by
  have h : ∃ t, e t = e i := ⟨i,rfl⟩
  rw [pick,dif_pos h,e.injective h.choose_spec]

theorem pick_inj : Function.Injective (pick e) := by
  apply Function.LeftInverse.injective (g := Sum.elim e id)
  intro j
  unfold pick
  split
  · rename_i h
    exact h.choose_spec
  · rfl

def fill (a : I → V) (z : J → V) : J → V := Sum.elim a z ∘ pick e

theorem fill_at (a : I → V) (z : J → V) (i : I) : fill e a z (e i) = a i := by
  simp [fill,hit]

variable [Fintype V] [Nonempty V] [DecidableEq V]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

theorem extend : Fair (fun p : (I → V) × (J → V) => fill e p.1 p.2) := by
  let eq := (Equiv.sumArrowEquivProdArrow I J V).symm
  have h : Fair eq := fun F => ex_equiv eq F
  exact h.comp (restrict ⟨pick e,pick_inj e⟩)

theorem column {f : A → I → V} (h : Fair f) :
    Fair (fun p : A × (J → V) => fill e (f p.1) p.2) :=
  (h.prod (g:=@id (J → V)) (fun _ => rfl)).comp (extend e)

#print axioms column
end Fair
end
end Uniform2754.Calls
