import ReaderPMCopies2752
import ReaderPMInstall2752
import Uniform2752ReaderExchange

/-! ReaderPM2752. NonceRisk.hI's PM identity on the completed grid.
B groups the raw replica, player coins and the two key halves. -/
namespace Uniform2752.Reader.PM
open ShrincsGolf Alias29.U2754.Images
open Alias29.U2752.Coupled (Adaptive Cells exchange exchange_bijective)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
open Uniform2754.Calls.Wire (Ring)
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2100000

def stepPerm {Q A C : Type} [Fintype A] {N : Finset Q} {n : ℕ}
    (S : Adaptive (A := A) N n)
    (split : C ≃ (Cells N → A) × (Fin n → A)) (usable : Prop) : Equiv.Perm C :=
  if usable then
    split.trans ((Equiv.ofBijective (exchange S) (exchange_bijective S)).trans split.symm)
  else Equiv.refl C

variable {D : Finset Query} {J Z B K W : Type}
    [Fintype J] [Fintype Z] [Fintype B] [Fintype K] [Fintype W]
    {C : B → Type} [∀ b, Fintype (C b)] [∀ b, Nonempty (C b)]
    {R : B → K → Type} [∀ b k, Fintype (R b k)]
    (a : ∀ b k, W ≃ C b × R b k) (F : ∀ b, K → Equiv.Perm (C b))
    (ψ : ∀ b, (↥D → BitVec 256) ≃ K × C b)
    (sd : B → BitVec 128) (cover : ∀ b i, request (sd b) i ∈ D) (r : B → RawTable)

def grid (b : B) (k : K) (w : W) :=
  install (sd b) D (cover b) (r b) (completed (a b) (F b) (ψ b) k w)

variable (slots : J ↪ Ring) (inside : ∀ j, ringQuery (slots j) ∈ D)
    (P : B → (↥D → BitVec 256) → Prop)
    (keep : ∀ b f g, P b f → (∀ q, (¬ ∃ j, ringCells slots inside j = q) → g q = f q) → P b g)

def mark (x : J → BitVec 256) (b : B) (f : ↥D → BitVec 256) : ℚ :=
  if P b f ∧ f ∘ ringCells slots inside = x then 1 else 0

include keep in
theorem grid_equal (x y : J → BitVec 256) (b : B) :
    (∑ k, ∑ w, mark slots inside P x b (grid a F ψ sd cover r b k w)) =
      ∑ k, ∑ w, mark slots inside P y b (grid a F ψ sd cover r b k w) :=
  completed_equal (a b) (F b) (ψ b)
    (fun z => mark slots inside P x b (install (sd b) D (cover b) (r b) z))
    (fun z => mark slots inside P y b (install (sd b) D (cover b) (r b) z))
    (installed_flat slots inside (sd b) (cover b) (r b) (P b) (keep b) x y)

include keep in
theorem grid_pm (index : Z ≃ B × K × W)
    (π : Z → Prop) (v : Z → J → BitVec 256)
    (test : ∀ z, π z ↔ P (index z).1
      (grid a F ψ sd cover r (index z).1 (index z).2.1 (index z).2.2))
    (read : ∀ z, π z → v z =
      grid a F ψ sd cover r (index z).1 (index z).2.1 (index z).2.2 ∘ ringCells slots inside)
    (g : (J → BitVec 256) → ℚ) :
    (∑ z ∈ univ.filter π, g (v z)) =
      ((univ.filter (fun z => π z ∧ v z = 0)).card : ℚ) * ∑ x, g x := by
  have split (x : J → BitVec 256) :
      (∑ z, if π z ∧ v z = x then (1 : ℚ) else 0) =
      ∑ b, ∑ k, ∑ w, mark slots inside P x b (grid a F ψ sd cover r b k w) := by
    let G (u : B × K × W) :=
      mark slots inside P x u.1 (grid a F ψ sd cover r u.1 u.2.1 u.2.2)
    have e : (∑ z, if π z ∧ v z = x then (1 : ℚ) else 0) = ∑ u, G u := by
      refine Fintype.sum_equiv index _ _ fun z => ?_
      by_cases h : π z
      · simp only [G,mark,← test z,h,read z h]
      · simp [G,mark,← test z,h]
    simpa only [G,Fintype.sum_prod_type] using e
  apply weighted
  intro x
  rw [split x]
  calc
    _ = ∑ b, ∑ k, ∑ w, mark slots inside P 0 b (grid a F ψ sd cover r b k w) :=
      sum_congr rfl fun b _ => grid_equal a F ψ sd cover r slots inside P keep x 0 b
    _ = _ := by
      rw [← split 0, ← sum_filter]
      simp

#print axioms grid_equal
#print axioms grid_pm
end
end Uniform2752.Reader.PM
