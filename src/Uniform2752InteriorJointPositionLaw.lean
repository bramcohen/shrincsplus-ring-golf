import Uniform2752InteriorJointDatePrefix
import Uniform2752InteriorJointFreshRank

/-! JointPositionLaw2752. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History.Sites
open Contacts Paths Batch Law
open Uniform2752InteriorBandCore.Exact (Atom combine Obs pairObs rankAtom digitObs)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
open Finset
open Uniform2752InteriorBandCore.Exact (MaskIn choicesObs repeatObs forced tableObs)

open Uniform2752InteriorBandCore.Exact (cutTest trim trimLaw rankToken block)
variable {X : Type} {m : ℕ}

theorem nestedMap {Y : Type} (P : X → Obs) (f : Y → X) (ys : List Y) :
    nestedObs P (ys.map f) = nestedObs (fun y => P (f y)) ys := by
  induction ys with
  | nil => rfl
  | cons y ys ih => exact congrArg (pairObs (P (f y))) ih

theorem nestedFn (P : X → Obs) (f : Fin m → X) :
    nestedObs P (List.ofFn f) = nestedObs (fun i => P (f i)) (List.ofFn (fun i : Fin m => i)) := by
  simpa only [List.map_ofFn,Function.comp_def] using nestedMap P f (List.ofFn (fun i : Fin m => i))

variable [Fintype X] (b : ℕ) (M : MaskIn) (fs cs : List X) (es : Fin m → X)
local notation "xs" => ((fs ++ cs) ++ List.ofFn es)
local notation "Dates" => (Fin m → AllowedDay M)

def positionTest (R : Dates → X → ℕ) (F : Atom → ℚ) (t : Fin (radix b)) (d : Dates) :=
  avg fun y : X → Fin (radix b) => avg fun z : X → Fin 16 =>
    F (foldAtoms (fun x => rankAtom b t (y x) (R d x) (z x)) xs)

theorem positionLaw (R : Dates → X → ℕ) (nd : xs.Nodup)
    (len : fs.length = forced M)
    (hf : ∀ d x, x ∈ fs → R d x = M.force)
    (hc : ∀ d x, x ∈ cs → R d x = 0)
    (he : ∀ d i, R d (es i) = (d i).val.val+1)
    (F : Atom → ℚ) (t : Fin (radix b)) :
    tableObs b M cs.length m t F = ∑ d, positionTest b M fs cs es R F t d := by
  rw [datePrefix]
  apply sum_congr rfl
  intro d _
  let P := fun x => digitObs b t (R d x)
  have eq : nestedObs P (List.ofFn es) =
      nestedObs (fun j : AllowedDay M => digitObs b t (j.val.val+1)) (List.ofFn d) := by
    rw [nestedFn,nestedFn _ d]
    simp only [P,he]
  have f : ∀ x ∈ fs, P x = digitObs b t M.force := fun x h => congrArg _ (hf d x h)
  have c : ∀ x ∈ cs, P x = digitObs b t 0 := fun x h => congrArg _ (hc d x h)
  rw [positionTest,freshRank b t (R d) xs nd]
  change _ = nestedObs P xs F
  rw [nestedAppend,nestedAppend,nestedSame _ _ _ f,nestedSame _ _ _ c,len,eq]

theorem visiblePositions (R : Dates → X → ℕ) (nd : xs.Nodup)
    (len : fs.length = forced M)
    (hf : ∀ d x, x ∈ fs → R d x = M.force)
    (hc : ∀ d x, x ∈ cs → R d x = 0)
    (he : ∀ d i, R d (es i) = (d i).val.val+1)
    (F : Atom → ℚ) :
    ((trim M.after ((List.finRange (radix b)).flatMap
      (fun t => block M (rankToken b t) 1 cs.length m))).map F).sum =
    (radix b : ℚ) * ((radix b : ℚ)*16)^(forced M+cs.length+m) *
      avg (fun t => ∑ d, positionTest b M fs cs es R (cutTest M.after F) t d) := by
  rw [← trimLaw b M cs.length m F]
  simp_rw [positionLaw b M fs cs es R nd len hf hc he]

#print axioms nestedMap
#print axioms nestedFn
#print axioms positionLaw
#print axioms visiblePositions
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History.Sites
