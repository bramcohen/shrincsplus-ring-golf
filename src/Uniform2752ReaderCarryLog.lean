import Uniform2752ReaderRowsLog

/-! ReaderShortListsLog2752 §1.3. Carry requests are determined
before the row block is installed. -/
namespace Uniform2752.Reuse.Mask.LogRows
open ShrincsGolf Alias29.Shortage Alias29.U2754.Images
open Short2755.Primary.RootGame.FitsCert
open Uniform2752.CountScreen (newCT)
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16000
attribute [local irreducible] layoutDeep

variable {D : Finset Query} {A : Type} {l : ℕ} {R : RowLayout D A} {H : Set D}
    (hb : Bank.book ⊆ D) (s : Step R H l)

def Step.carry (a : A) (x : D → Ans) : Fin (newCT (l+1)) :=
  ((s.tag hb a x).map fun t => t.2.2).getD ⟨0,s.pos⟩

theorem Step.carry_hi (a : A) (x y : D → Ans) (h : ∀ d ∈ H, x d = y d) :
    s.carry hb a x = s.carry hb a y := by
  have e : s.tag hb a x = s.tag hb a y := (s.row hb).e_hi a x y h
  rw [Step.carry, Step.carry, e]

theorem Step.carry_active (a : A) (x : D → Ans) (t : Tri l) (c : Fin (newCT (l+1)))
    (h : s.tag hb a x = some (a,t,c)) : s.carry hb a x = c := by
  rw [Step.carry, h]
  rfl

variable (C : Calls D)

def ownerCarry (p : P) (x : D → Ans) : Fin (newCT 0) :=
  ((Uo₀ hb C).t p x : P × Fin (newCT 0)).2

theorem ownerCarry_hi (p : P) (x y : D → Ans) (h : ∀ d ∈ upperHiLeaf (layoutDeep D), x d = y d) :
    ownerCarry hb C p x = ownerCarry hb C p y :=
  congrArg (fun t : P × Fin (newCT 0) => t.2) ((Uo₀ hb C).t_hi p x y h)

end
end Uniform2752.Reuse.Mask.LogRows
