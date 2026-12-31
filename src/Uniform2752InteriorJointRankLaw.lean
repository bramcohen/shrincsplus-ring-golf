import Uniform2752InteriorJointListLaw

/-! JointListLaw2752. -/
namespace Uniform2752InteriorBandCore.Exact
open Short2755.Primary.RootGame.Alias29.Paths
open Short2755.Primary.RootGame.Alias29.Reentry
open Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

def digitObs (b : ℕ) (t : Fin (radix b)) (r : ℕ) : Obs :=
  fun F => avg fun y => avg fun z => F (rankAtom b t y r z)

theorem finScale {n : ℕ} (hn : 0 < n) (g : Fin n → ℚ) :
    (n : ℚ) * avg g = ((List.finRange n).map g).sum := by
  have l : List.finRange n = List.ofFn (fun i : Fin n => i) := by
    apply List.ext_getElem (by simp)
    intro i h₁ h₂
    simp
  have nz : (n : ℚ) ≠ 0 := by positivity
  rw [l,List.map_ofFn,List.sum_ofFn,avg,Fintype.card_fin,mul_div_cancel₀ _ nz] <;> rfl

theorem digitLaw (b : ℕ) (t : Fin (radix b)) (r : ℕ) :
    Represents (digitObs b t r) (rankToken b t r) ((radix b : ℚ)*16) := by
  intro F
  rw [mul_comm _ (16:ℚ),mul_assoc,digitObs,finScale (limits b).1,rankToken]
  apply listScale
  intro i
  rw [List.map_map]
  exact finScale (n := 16) (by decide) (fun z => F (rankAtom b t i r z))

def choicesObs (M : MaskIn) (P : ℕ → Obs) (l : List ℕ) (p : Obs) : Obs :=
  l.foldl (fun f j => if M.support.testBit j then fun F => f F + P (j+1) F else f) p

theorem choicesLaw (M : MaskIn) (P : ℕ → Obs) (X : ℕ → List Atom) (D : ℚ)
    (h : ∀ i, Represents (P i) (X i) D) :
    Represents (choicesObs M P (List.range 4) (fun _ => 0)) (alternatives M X) D := by
  have go (l : List ℕ) (p : Obs) (x : List Atom) (ok : Represents p x D) :
      Represents (choicesObs M P l p) (l.foldl (extend M X) x) D := by
    induction l generalizing p x with
    | nil => exact ok
    | cons i l ih =>
      unfold choicesObs
      rw [List.foldl_cons,List.foldl_cons]
      apply ih
      unfold extend
      split
      · exact ok.add (h _)
      · exact ok
  exact go _ _ [] (by intro F; simp)

#print axioms finScale
#print axioms digitLaw
#print axioms choicesLaw
end
end Uniform2752InteriorBandCore.Exact
