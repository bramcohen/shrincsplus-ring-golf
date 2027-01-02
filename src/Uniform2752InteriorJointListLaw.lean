import Uniform2752InteriorJointRankAtoms
import Uniform2752InteriorFoldLaw

/-! JointListLaw2752. -/
namespace Uniform2752InteriorBandCore.Exact
open Short2755.Primary.RootGame.Alias29.Paths
open Short2755.Primary.RootGame.Alias29.Reentry
open Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

abbrev Obs := (Atom → ℚ) → ℚ
def Represents (P : Obs) (xs : List Atom) (D : ℚ) :=
  ∀ F : Atom → ℚ, D * P F = (xs.map F).sum

def pairObs (P Q : Obs) : Obs := fun F => P (fun x => Q (fun y => F (combine x y)))

def repeatObs (P : Obs) : ℕ → Obs
  | 0 => fun F => F (15,0,1)
  | n+1 => pairObs (repeatObs P n) P

variable {P Q : Obs} {xs ys : List Atom} {D E : ℚ}

theorem Represents.add (p : Represents P xs D) (q : Represents Q ys D) :
    Represents (fun F => P F + Q F) (xs ++ ys) D := by
  intro F
  rw [mul_add,p F,q F,List.map_append,List.sum_append]

theorem listScale {α : Type} (l : List α) (g : α → ℚ) (f : α → List Atom)
    (F : Atom → ℚ) (h : ∀ i, D * g i = ((f i).map F).sum) :
    D * (l.map g).sum = ((l.flatMap f).map F).sum := by
  induction l with
  | nil => simp
  | cons i l ih => rw [List.map_cons,List.sum_cons,mul_add,h,ih,List.flatMap_cons,
      List.map_append,List.sum_append]

theorem Represents.crossed (p : Represents P xs D) (q : Represents Q ys E) :
    Represents (pairObs P Q) (cross xs ys) (D*E) := by
  intro F
  rw [mul_comm D E,mul_assoc,pairObs,p]
  apply listScale
  intro i
  rw [q,List.map_map]
  rfl

theorem Represents.repeated (p : Represents P xs D) (n : ℕ) :
    Represents (repeatObs P n) (copies xs n) (D^n) := by
  induction n with
  | zero => intro F; simp [repeatObs,copies]
  | succ n ih => rw [repeatObs,copies,pow_succ]; exact ih.crossed p

#print axioms Represents.add
#print axioms listScale
#print axioms Represents.crossed
#print axioms Represents.repeated
end
end Uniform2752InteriorBandCore.Exact
