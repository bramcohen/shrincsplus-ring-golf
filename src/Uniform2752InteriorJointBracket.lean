import Uniform2752InteriorJointRefresh
import Uniform2752InteriorJointTrimLaw

/-! JointBracket2752. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History.Sites
open Contacts Paths Batch Law
open Uniform2752InteriorBandCore.Exact (Atom combine Obs pairObs rankAtom digitObs)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
open Uniform2752InteriorBandCore.Exact (repeatObs MaskIn choicesObs forced tableObs)
def unitObs : Obs := fun F => F (15,0,1)

theorem combineAssoc (x y z : Atom) : combine (combine x y) z = combine x (combine y z) := by
  simp [combine,Nat.and_assoc,Nat.add_assoc,Nat.mul_assoc]

theorem combineUnit (x : Atom) : combine (15,0,1) x = x ∧ combine x (15,0,1) = x := by
  have both : ∀ i : Fin 16, 15 &&& i.val = i.val ∧ i.val &&& 15 = i.val := by decide
  rcases x with ⟨i,c,m⟩
  have h : (15 : Fin 16).val = 15 := rfl
  simp [combine,h,(both i).1,(both i).2]

theorem pairAssoc (P Q R : Obs) : pairObs (pairObs P Q) R = pairObs P (pairObs Q R) := by
  funext F
  simp only [pairObs,combineAssoc]

theorem unitLeft (P : Obs) : pairObs unitObs P = P := by
  funext F
  simp only [unitObs,pairObs,(combineUnit _).1]

theorem unitRight (P : Obs) : pairObs P unitObs = P := by
  funext F
  simp only [unitObs,pairObs,(combineUnit _).2]

variable {X : Type}
theorem nestedAppend (P : X → Obs) (xs ys : List X) :
    nestedObs P (xs ++ ys) = pairObs (nestedObs P xs) (nestedObs P ys) := by
  induction xs with
  | nil => exact (unitLeft _).symm
  | cons x xs ih =>
    change pairObs (P x) (nestedObs P (xs ++ ys)) = pairObs (pairObs (P x) (nestedObs P xs)) _
    rw [ih,pairAssoc]

theorem repeatFront (Q : Obs) (n : Nat) :
    pairObs Q (repeatObs Q n) = repeatObs Q (n+1) := by
  induction n with
  | zero => exact (unitRight Q).trans (unitLeft Q).symm
  | succ n ih =>
    change pairObs Q (pairObs (repeatObs Q n) Q) = pairObs (repeatObs Q (n+1)) Q
    rw [← pairAssoc,ih]

theorem nestedSame (P : X → Obs) (Q : Obs) (xs : List X) (h : ∀ x ∈ xs, P x = Q) :
    nestedObs P xs = repeatObs Q xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change pairObs (P x) (nestedObs P xs) = repeatObs Q (xs.length+1)
    rw [h x (by simp),ih (fun y hy => h y (by simp [hy])),repeatFront]

theorem bracketTable (P : X → Obs) (b : Nat) (t : Fin (radix b)) (M : MaskIn)
    (fs cs es : List X) (len : fs.length = forced M)
    (hf : ∀ x ∈ fs, P x = digitObs b t M.force)
    (hc : ∀ x ∈ cs, P x = digitObs b t 0)
    (he : ∀ x ∈ es, P x = choicesObs M (digitObs b t) (List.range 4) (fun _ => 0)) :
    nestedObs P ((fs ++ cs) ++ es) = tableObs b M cs.length es.length t := by
  rw [nestedAppend,nestedAppend,nestedSame _ _ _ hf,nestedSame _ _ _ hc,nestedSame _ _ _ he,len]
  unfold tableObs
  change _ = pairObs (pairObs (pairObs unitObs _) _) _
  rw [unitLeft]

#print axioms combineAssoc
#print axioms combineUnit
#print axioms pairAssoc
#print axioms unitLeft
#print axioms unitRight
#print axioms nestedAppend
#print axioms repeatFront
#print axioms nestedSame
#print axioms bracketTable
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History.Sites
