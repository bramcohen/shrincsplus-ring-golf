import Uniform2754HighSourceOrbitDraw
import Uniform2754HighSourceSign
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
open Finset Contacts Batch Deck
open _root_.Alias29.Digest (Ticket)
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 14000
variable (t : Fin 46)

def invert (a : Ticket) := deal.symm (complement t (deal a))
theorem invertTwice (a : Ticket) : invert t (invert t a)=a := by
  rw [invert,invert,Equiv.apply_symm_apply,flipTwice t,Equiv.symm_apply_apply]

theorem invertTime (a : Ticket) : Event.turn (invert t a) t.val = !(Event.turn a t.val) := by
  change (deal (invert t a)).2.1 t = !(deal a).2.1 t
  rw [invert,Equiv.apply_symm_apply]
  simp [complement]

theorem invertSite (k : Fin 3) (a : Ticket) :
    (Event.path k (invert t a)).site t.val = (Event.path k a).site t.val := by
  apply knownSite k (cut:=0) _ _ le_rfl
  unfold known invert
  rw [Equiv.apply_symm_apply]
  exact ⟨rfl,fun j h => if_neg (ne_of_lt h),fun _ _ => rfl⟩

def mirror (x : Bucket 3) := Function.update x 2 (invert t (x 2))

theorem mirrorTwice (x : Bucket 3) : mirror t (mirror t x)=x := by
  simp [mirror,invertTwice]

def reflected : Equiv.Perm (Bucket 3) :=
  ⟨mirror t,mirror t,mirrorTwice t,mirrorTwice t⟩

def foldWeight (out : Bool) (A : Bucket 3 → Prop) (x : Bucket 3) :=
  if Event.turn (x 2) t.val=out then Masks.ind (A x)+Masks.ind (A (mirror t x)) else 0

theorem sameAvg {X : Type} [Fintype X] (e : Equiv.Perm X) (f : X → ℚ) :
    avg (fun x => f (e x)) = avg f := by
  unfold avg
  rw [Equiv.sum_comp]

theorem foldAverage (out : Bool) (A : Bucket 3 → Prop) :
    avg (foldWeight t out A) = probability A := by
  have inv (f : Bucket 3 → ℚ) : avg (fun x => f (mirror t x)) = avg f := by
    exact sameAvg (reflected t) f
  have turn (x : Bucket 3) : Event.turn (mirror t x 2) t.val = !(Event.turn (x 2) t.val) := by
    simp [mirror,invertTime]
  let f := foldWeight t out A
  let g := fun x => Masks.ind (A x)
  have he : (fun x => f x+f (mirror t x))=(fun x => g x+g (mirror t x)) := by
    funext x
    simp only [f,g,foldWeight,turn,mirrorTwice]
    cases out <;> cases Event.turn (x 2) t.val <;> simp [add_comm]
  have z := congrArg avg he
  rw [avgPlus,avgPlus,inv,inv] at z
  change avg f=avg g
  linarith only [z]
#print axioms foldAverage
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
