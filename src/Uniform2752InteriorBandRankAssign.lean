import Uniform2752InteriorBandRankRule
import Uniform2752InteriorBandMatchPaid

/-! Use the local label rules at each valid configuration.
The history comparison only needs the rate at the actual label. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.RootElim.Model
open Finset Labels
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {ι ρ Λ Ω : Type} [Fintype ρ] [LinearOrder ρ] [Fintype Λ]
    {M : Model ι ρ} {I : Finset ρ} {b : ι → ℚ}

abbrev Rules (M : Model ι ρ) (I : Finset ρ) (b : ι → ℚ) (Λ : Type) [Fintype Λ] :=
  ∀ c, M.ok I c → Rule (M.U I c) (M.basic I b c) Λ

namespace Rules
variable (r : Rules M I b Λ) (fallback : Λ)

def list (c : ρ → Conf ι) : Order Λ where
  length := (M.U I c).card
  w := if h : M.ok I c then ((r c h).order fallback).w else fun _ _ _ => 0
  c := if h : M.ok I c then ((r c h).order fallback).c else fun _ => 0

theorem list_eq {c : ρ → Conf ι} (hc : M.ok I c) :
    list r fallback c = (r c hc).order fallback := by
  unfold list
  rw [dif_pos hc,dif_pos hc]
  rfl

def assign : M.Assignment I b Λ where
  order := list r fallback
  valid := fun c hc => by rw [list_eq r fallback hc]; exact (r c hc).valid fallback
  site := fun c hc => (r c hc).sites
  charge := by
    intro c hc i
    have hi : i.val < (M.U I c).card := i.isLt
    simp only [list,dif_pos hc,Rule.order,dif_pos hi]
    rfl

theorem fits (label : Ω → ι → Λ) (x : Ω) (c : ρ → Conf ι) (hc : M.ok I c)
    (A : Finset ι) (f : ι → ℚ)
    (rate : ∀ y ∈ M.U I c, (if y ∈ A then 1 else f y) ≤ (r c hc).rate y (label x) (label x y)) :
    (assign r fallback).FitsList c hc ((assign r fallback).encode fallback label c x) A f := by
  intro i
  have a := (r c hc).actual fallback (label x) i
  have hi := rate _ ((r c hc).sites i).property
  rw [← a] at hi
  have code : (assign r fallback).encode fallback label c x =
      fun j => label x ((r c hc).sites j).val := by
    funext j
    exact dif_pos hc
  rw [code]
  simp only [dif_pos hc,assign,list]
  exact hi

#print axioms fits
end Rules
end
end Short2755.Primary.RootGame.Alias29.Contacts.RootElim.Model
