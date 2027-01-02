import Uniform2752InteriorJointDateExpansion

/-! JointDateExpansion2752. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History.Sites
open Contacts Paths Batch Law
open Uniform2752InteriorBandCore.Exact (Atom combine Obs pairObs rankAtom digitObs)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
open Finset
open Uniform2752InteriorBandCore.Exact (MaskIn choicesObs repeatObs forced tableObs)
variable {I : Type} [Fintype I]

theorem pairDist {P Q : Obs} (p : distributes P) (q : distributes Q) :
    distributes (pairObs P Q) := by
  intro J inst f
  unfold pairObs
  have e (x : Atom) : Q (fun y => ∑ i, f i (combine x y)) =
      ∑ i, Q (fun y => f i (combine x y)) :=
    q (fun i y => f i (combine x y))
  simp_rw [e]
  exact p (fun i x => Q (fun y => f i (combine x y)))

theorem repeatDist {P : Obs} (p : distributes P) (n : ℕ) :
    distributes (repeatObs P n) := by
  induction n with
  | zero => intro J inst f; rfl
  | succ n ih => exact pairDist ih p

theorem datePrefix (b : ℕ) (t : Fin (radix b)) (M : MaskIn) (c m : ℕ) (F : Atom → ℚ) :
    tableObs b M c m t F =
      ∑ d : Fin m → AllowedDay M,
        pairObs (pairObs (repeatObs (digitObs b t M.force) (forced M))
          (repeatObs (digitObs b t 0) c))
          (nestedObs (fun j : AllowedDay M => digitObs b t (j.val.val+1)) (List.ofFn d)) F := by
  let P := fun j : AllowedDay M => digitObs b t (j.val.val+1)
  let Q := pairObs (repeatObs (digitObs b t M.force) (forced M))
    (repeatObs (digitObs b t 0) c)
  have h : distributes Q := pairDist (repeatDist (digitDistributes b t M.force) _)
    (repeatDist (digitDistributes b t 0) _)
  have e : choicesObs M (digitObs b t) (List.range 4) (fun _ => 0) =
      (fun G => ∑ j, P j G) := funext (enabledSum M (digitObs b t))
  have first : tableObs b M c m t =
      pairObs Q (repeatObs (fun G => ∑ j, P j G) m) := by
    rw [← e]
    exact congrArg (fun g => pairObs (pairObs g (repeatObs (digitObs b t 0) c))
      (repeatObs (choicesObs M (digitObs b t) (List.range 4) (fun _ => 0)) m))
      (unitLeft (repeatObs (digitObs b t M.force) (forced M)))
  rw [first]
  change Q (fun x => repeatObs (fun G => ∑ j, P j G) m (fun y => F (combine x y))) = _
  simp_rw [dateExpansion P (fun j => digitDistributes b t (j.val.val+1))]
  exact h (fun (d : Fin m → AllowedDay M) x =>
    nestedObs P (List.ofFn d) (fun y => F (combine x y)))

#print axioms pairDist
#print axioms repeatDist
#print axioms datePrefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History.Sites
