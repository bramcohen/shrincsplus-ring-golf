import Uniform2752InteriorJointRefresh

/-! JointRefresh2752. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History.Sites
open Contacts Paths Batch Law
open Uniform2752InteriorBandCore.Exact (Atom combine Obs pairObs rankAtom digitObs)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
variable {X Y : Type}

def pairFields {Z : Type} : ((X → Y) × (X → Z)) ≃ (X → Y × Z) where
  toFun p i := (p.1 i,p.2 i)
  invFun f := (fun i => (f i).1,fun i => (f i).2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem freshRank [Fintype X] (b : ℕ) (t : Fin (radix b)) (birth : X → ℕ)
    (xs : List X) (nd : xs.Nodup) (F : Atom → ℚ) :
    avg (fun y : X → Fin (radix b) => avg (fun z : X → Fin 16 =>
      F (foldAtoms (fun x => rankAtom b t (y x) (birth x) (z x)) xs))) =
      nestedObs (fun x => digitObs b t (birth x)) xs F := by
  letI : Nonempty (Fin (radix b)) := ⟨⟨0,(limits b).1⟩⟩
  let f := fun (x : X) (p : Fin (radix b) × Fin 16) => rankAtom b t p.1 (birth x) p.2
  let g := fun u : X → Fin (radix b) × Fin 16 => F (foldAtoms (fun x => f x (u x)) xs)
  have eq : (fun x G => avg fun p => G (f x p) : X → Obs) =
      (fun x => digitObs b t (birth x)) := by
    funext x G
    exact avg_prod (fun p => G (f x p))
  rw [← eq]
  exact (avg_prod (fun p => g (pairFields p))).symm.trans
    ((avg_transport pairFields g).trans (refreshLaw f xs nd F))

#print axioms freshRank
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History.Sites
