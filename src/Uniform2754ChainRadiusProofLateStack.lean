import Uniform2754ChainRadiusProofLateRoll
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open Pool Pool.BatchData Assignment Bands Bands.Cohorts
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000

open Bands.Cohorts.Early
variable {n : ℕ} {g : Fin n → Status} {i : Fin 3} {m : Mask} {d : Fin 4}
    {choose : Guide} {r : Fin n → Choice}

open PackedRow
namespace Duty
open Wide.History2754.Draws
local notation "T" => afterwards 7 g defer r

namespace LatePair

def trace : List (Fin 4) → (Cards → ℚ) → ℚ
  | [],G => G []
  | i::ds,G => trace ds (fun b => G (A i::b)) + trace ds (fun b => G (B i::B i::b)) / 2

def runLate (q : ℕ) :=
  stackList ceilingDepth (fun i => due q i q) (f q) 521

theorem expand (q : ℕ) (ok : ∀ i, Check q i (due q i q)) (ds : List (Fin 4)) (G : Cards → ℚ)
    (lim : ∀ a : Cards, 2 < a.length → G a=0) :
    runLate q ds G = trace ds G := by
  unfold runLate
  induction ds generalizing G with
  | nil => rfl
  | cons i ds ih =>
    rw [stackList,trace]
    have z (a : Cards) (ha : 2 < a.length) : (fun b => G (a++b)) = fun _ => 0 := by
      funext b
      exact lim _ (by simp;omega)
    rw [roll (ok i) _ (fun a ha => by rw [z a ha,Sparse.stackZero])]
    simp only [List.cons_append,List.nil_append]
    rw [ih _ (fun a ha => lim _ (by simp;omega)),ih _ (fun a ha => lim _ (by simp;omega))]

#print axioms expand

end LatePair
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
