import Uniform2752InteriorJointRankLaw
import Uniform2752InteriorJointObservedBlock

/-! JointRefresh2752. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History.Sites
open Contacts Paths Batch Law
open Uniform2752InteriorBandCore.Exact (Atom combine Obs pairObs rankAtom digitObs)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
variable {X Y : Type}

def refreshAt (x : X) (p : Y × (X → Y)) : Y × (X → Y) :=
  (p.2 x,fun i => if i = x then p.1 else p.2 i)

theorem refreshTwice (x : X) (p : Y × (X → Y)) :
    refreshAt x (refreshAt x p) = p := by
  apply Prod.ext
  · simp [refreshAt]
  funext i
  by_cases h : i = x <;> simp [refreshAt,h]

def swapAt (x : X) : Y × (X → Y) ≃ Y × (X → Y) :=
  ⟨refreshAt x,refreshAt x,refreshTwice x,refreshTwice x⟩

theorem foldedEq (f g : X → Atom) (xs : List X) (eq : ∀ x ∈ xs, f x = g x) :
    foldAtoms f xs = foldAtoms g xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change combine (f x) (foldAtoms f xs) = combine (g x) (foldAtoms g xs)
    rw [eq x (by simp),ih (fun y hy => eq y (by simp [hy]))]

def nestedObs (P : X → Obs) (xs : List X) : Obs :=
  xs.foldr (fun x rest => pairObs (P x) rest) (fun F => F (15,0,1))

theorem refreshLaw [Fintype X] [Fintype Y] [Nonempty Y] (f : X → Y → Atom)
    (xs : List X) (nd : xs.Nodup) (F : Atom → ℚ) :
    avg (fun z : X → Y => F (foldAtoms (fun x => f x (z x)) xs)) =
      nestedObs (fun x G => avg fun y => G (f x y)) xs F := by
  induction xs generalizing F with
  | nil => exact avg_const _
  | cons x xs ih =>
    obtain ⟨out,rest⟩ := List.nodup_cons.mp nd
    let g := fun z : X → Y => F (foldAtoms (fun i => f i (z i)) (x::xs))
    refine (avg_snd (X := Y) g).symm.trans ?_
    rw [← avg_transport (swapAt x) (fun p : Y × (X → Y) => g p.2),avg_prod]
    change _ = avg (fun y => nestedObs (fun i G => avg fun u => G (f i u)) xs (fun a => F (combine (f x y) a)))
    apply congrArg avg
    funext y
    refine Eq.trans ?_ (ih rest (fun a => F (combine (f x y) a)))
    apply congrArg avg
    funext z
    change F (combine (f x (if x = x then y else z x))
      (foldAtoms (fun i => f i (if i = x then y else z i)) xs)) = _
    rw [if_pos rfl]
    refine congrArg (fun a => F (combine (f x y) a)) (foldedEq _ _ xs ?_)
    intro i hi
    rw [if_neg (show i ≠ x by rintro rfl; exact out hi)]

#print axioms refreshTwice
#print axioms foldedEq
#print axioms refreshLaw
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History.Sites
