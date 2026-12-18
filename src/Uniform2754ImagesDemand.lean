import Uniform2754ImagesDirectCharge
namespace Uniform2754.Calls.Wire.Opening
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Shp
open Alias29.Shortage (Ans Node merkleNodeOf rsd)
noncomputable section
set_option maxHeartbeats 720000
set_option maxRecDepth 4500
set_option exponentiation.threshold 600

def extensions (n t : ℕ) :=
  scan (fun _ _ => true) (List.finRange n) (List.finRange n) (n+n) 0 t
theorem allMatch (n t : ℕ) (f g : Fin n → Node) :
    tauH (eqr (rsd 0)) ((List.finRange n).map f) ((List.finRange n).map g) t =
      extensions n t := by
  have e : eqr (rsd 0) = (fun _ _ => true) := by
    funext x y
    exact decide_eq_true (show rsd 0 x = rsd 0 y from Fin.ext (by simp [rsd]))
  rw [e,extensions,show n+n = (List.finRange n).length + (List.finRange n).length by simp]
  simp only [scan_eq,tauH,List.length_map,discovered]

def halfDemand (t : ℕ) := 8 * extensions 5 t
def under (w : Width) (t : ℕ) :=
  let a := extensions (HSize w) t
  8*a + halfDemand ((a+1)/2) + halfDemand (a/2)
variable (w : Width)
theorem costSide (a : Quarters) (t : ℕ) :
    Weighted.work merkleNodeOf rsd Owner.ftsWeight (halfShape w) 1 t (tips w a) = halfDemand t := by
  unfold halfShape
  erw [Weighted.work]
  simp only [Weighted.work,Nat.add_zero]
  exact congrArg (8*·) (allMatch 5 t (merkleNodeOf ∘ a.1 0) (merkleNodeOf ∘ a.2 0))

theorem costPrivate (a : Both w) (z : Answers × Answers) (t : ℕ)
    (g : Goodn merkleNodeOf rsd (privateShape w) (subTape w (a,z))) :
    Weighted.work merkleNodeOf rsd Owner.ftsWeight (privateShape w) 2 t (subTape w (a,z)) =
      under w t := by
  unfold privateShape at g ⊢
  erw [Goodn] at g
  erw [Weighted.work]
  simp only [subTape] at *
  rw [half_values w a.1 z.1 g.1.1,half_values w a.2 z.2 g.1.2]
  unfold labels
  rw [allMatch]
  unfold sideTape
  simp only [show (2:ℕ)-1 = 1 by decide,costSide]
  rfl
#print axioms costPrivate
end
end Uniform2754.Calls.Wire.Opening
