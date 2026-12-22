import Uniform2754CompleteReuseGrid
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 1000000

namespace Coins.Account.CarrierEncode
open Paired PhysicalRanks Paths CarrierPaid Coins.Account.CarrierFits
open Coins.Account.CarrierAlign Coins.Account.CarrierValid Coins.Account.CarrierFirst
open Coins.Account.CarrierEvent
open Forest.Physical.CarrierBridge
variable {n s j B q f : ℕ} {k : Fin 3} {J : Type} [Fintype J]
open Rolling Colors CarrierTapePaid CarrierClose

open CarrierSupply CarrierRolled CarrierAccept

def blockAt (d : ℕ) (w z : Rolling.Census) (a r : ℕ) :=
  inverseShape (decide (d=32)) (sourceOf w) z w.a a r

def boxRows (d : ℕ) (w z : Rolling.Census) :=
  ((range (z.a+1) ×ˢ range (w.a+1)).image
    (fun t => blockAt d w z t.1 t.2)).filter shapeValid

theorem eligible_eq (d : ℕ) (w z : Rolling.Census) (σ : CarrierAccept.Shape)
    (pay : advanceNum n (decide (d=32)) σ (sourceOf w) z w.a 0 ≠ 0)
    (ok : shapeValid σ) : σ ∈ boxRows d w z := by
  simp only [advanceNum] at pay
  split at pay
  next h =>
    obtain ⟨_,_,_,ha,hr,eq⟩ := inverseRow _ _ _ σ ok _ _ h.1 h.2
    refine mem_filter.mpr ⟨mem_image.mpr ⟨(σ.2.2.2.2.1,σ.2.2.2.2.2),?_,eq.symm⟩,ok⟩
    exact mem_product.mpr ⟨mem_range.mpr (by dsimp;omega),mem_range.mpr (by dsimp;omega)⟩
  exact (pay rfl).elim

def termAt (n d : ℕ) (W : MenuGrid) (w z : Rolling.Census) (σ : CarrierAccept.Shape) :=
  W (sourceOf w) σ * advanceNum n (decide (d=32)) σ (sourceOf w) z w.a 0

theorem box_eq (n d : ℕ) (W : MenuGrid) (w z : Rolling.Census) :
    transferAt n d W w z = ∑ σ ∈ boxRows d w z, termAt n d W w z σ := by
  let A := candidateRows d (sourceOf w) z
  let B := boxRows d w z
  let F := termAt n d W w z
  have both (σ) (m : σ ∈ A ∪ B) (ne : F σ ≠ 0) : σ ∈ A ∧ σ ∈ B := by
    have hv : shapeValid σ := (mem_union.mp m).elim
      (fun a => (mem_filter.mp a).2) (fun b => (mem_filter.mp b).2)
    have pay : advanceNum n (decide (d=32)) σ (sourceOf w) z w.a 0 ≠ 0 :=
      right_ne_zero_of_mul ne
    exact ⟨candidate_of_payment d σ hv pay,eligible_eq d w z σ pay hv⟩
  change (∑ σ ∈ A, F σ) = ∑ σ ∈ B, F σ
  trans ∑ σ ∈ A ∪ B, F σ
  · apply sum_subset subset_union_left
    exact fun σ m no => Classical.byContradiction fun ne => no (both σ m ne).1
  · symm
    apply sum_subset subset_union_right
    exact fun σ m no => Classical.byContradiction fun ne => no (both σ m ne).2

def inBox (n d : ℕ) (W : MenuGrid) (w z : Rolling.Census) (a r : ℕ) :=
  if shapeValid (blockAt d w z a r) then termAt n d W w z (blockAt d w z a r) else 0

theorem transfer_box (n d : ℕ) (W : MenuGrid) (w z : Rolling.Census) :
    transferAt n d W w z =
      ∑ a ∈ range (z.a+1), ∑ r ∈ range (w.a+1), inBox n d W w z a r := by
  have inj : Function.Injective (fun t : ℕ × ℕ => blockAt d w z t.1 t.2) := by
    intro x y h
    exact Prod.ext (congrArg (fun σ : CarrierAccept.Shape => σ.2.2.2.2.1) h)
      (congrArg (fun σ : CarrierAccept.Shape => σ.2.2.2.2.2) h)
  rw [box_eq,boxRows,sum_filter,sum_image inj.injOn,sum_product]
  rfl

#print axioms transfer_box

end Coins.Account.CarrierEncode
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
