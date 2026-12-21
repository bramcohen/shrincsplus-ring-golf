import Uniform2754ChainLateProofDpCompatible
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open Reentry.Paired Paths
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
namespace StopCover

theorem point_nn (width t D : ℕ) (v : Bool) : 0 ≤ pointRate width t D v := by
  unfold pointRate
  refine le_trans ?_ (le_max_right _ _)
  split
  · positivity
  · exact le_rfl

theorem point_mono (width t D : ℕ) :
    pointRate width t D true ≤ pointRate width t D false := by
  unfold pointRate
  apply max_le_max le_rfl
  simp only [Bool.true_eq_false,false_and,if_false,true_and]
  split
  · positivity
  · exact le_rfl

namespace Ranked
variable {n j : ℕ} (k : Fin 3) (p : Profile) (coarse : Bool)
    (price : List ℕ → List ℕ → ℕ → Bool → ℚ)
open CensusDp
set_option maxRecDepth 6000

def remaining (n j : ℕ) :=
  valueAt n j coarse (pointRate (Event.width k)) price p.recent p.high p.mid

def initialCost (n j : ℕ) :=
  binMean k n (fun i => remaining k p coarse price n j 0 (initialHistory i))

def DailyCover (n j : ℕ) :=
  ∀ t ≤ j, ∀ b, Contracts k p (compatible k p coarse)
    (remaining k p coarse price n j) t (b : Node n j)

theorem payments_bound (hj : j < 44) (hp : ∀ l d t b, 0 ≤ price l d t b)
    (cover : DailyCover k p coarse price n j) :
    avg (fun x => avg (fun y : Bucket n => payments k p j x y)) ≤
      initialCost k p coarse price n j :=
  node_cover k p (compatible k p coarse) hj (remaining k p coarse price n j)
    (value_nn _ _ _ _ _ _ _ _ (point_nn _) hp)
    (compatible_zero k p coarse) cover

theorem mass_bound (hn : 0 < n) (long : 12 ≤ j) (hj : j < 44) (gridmem : p ∈ grid n)
    (hp : ∀ l d t b, 0 ≤ price l d t b) (cover : DailyCover k p coarse price n j) :
    mass (book k hn hj) p ≤ Load.unitCap k * initialCost k p coarse price n j :=
  (mass_payments k p hn long hj gridmem).trans
    (mul_le_mul_of_nonneg_left (payments_bound k p coarse price hj hp cover) (Load.capPos _))

#print axioms point_mono
#print axioms mass_bound
end Ranked
end StopCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
