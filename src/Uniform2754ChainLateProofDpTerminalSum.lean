import Uniform2754ChainLateProofDpCrowdFee
import Uniform2754ChainLateProofDpFinalTurns
import Uniform2754ChainLateProofDpShape
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open Reentry.Paired Paths
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
namespace StopCover
namespace Ranked
variable {n j : ℕ} (k : Fin 3) (p : Profile)
open CensusDp
set_option maxRecDepth 6000

variable (coarse : Bool) (b : Node n j)

theorem terminal_sum (long : 12 ≤ j) (hj : j < 44)
    (e : Sample n j) (he : e ∈ crowd k p coarse b) :
    (∑ d ∈ crowd k p coarse b, sampleFee k j d * carryAt k j b d * atomMass d) ≤
      boxMass b.cell.target b.cell.lane * (finalWeight j b.history * closeCost j e.2.2.2 j) := by
  obtain ⟨u,A,h,desc⟩ := (mem_filter.mp he).2.2 le_rfl
  have shape := shape_of_plan k h.2.1 desc
  let x := rerank k e.1 u.2
  let y := rerankBucket k e.2.1 u
  let U := crowd k p coarse b
  have sub : ∀ d ∈ U, b.cell.target d.1 ∧ ∀ i, b.cell.lane i (d.2.1 i) :=
    fun _ m => (mem_filter.mp m).2.1.1
  have inj := crowd_inj k p coarse b
  have stay := crowd_stay k p coarse b hj
  have ht : j < 46 := by omega
  have same (d : Sample n j) (hd : d ∈ U) :
      sampleFee k j d * carryAt k j b d =
        dayWeight k d.1 d.2.1 d.2.2.1 j * carryAt k j b d * closeCost j e.2.2.2 j := by
    unfold sampleFee paymentAt
    rw [crowd_masks k p coarse b d e hd he,mul_right_comm]
  have pos := close_nn e.2.2.2 j j
  cases pair : b.pair with
  | none =>
    refine single_final U inj _ _ x y ht b.live shape.target sub stay
      (fun i hi => shape.lanes i (mem_union.mpr (.inl hi))) _ shape.live
      (by rw [shape.pend,pair]; rfl) (fun d => sampleFee k j d * carryAt k j b d) _ pos ?_
    intro d hd
    rw [same d hd]
    exact mul_le_of_le_one_left pos (crowd_single k p coarse b pair d hd)
  | some q =>
    let a := Event.turn x (j-1)
    obtain ⟨ne,off⟩ := shape.pair q pair
    have diff : q a ≠ q (!a) := by cases a; exact ne; exact ne.symm
    have lanes : ∀ i ∈ insert (q a) (insert (q (!a)) b.live),
        b.cell.lane i = pathPrefix k (y i) j := by
      intro i hi
      apply shape.lanes
      rw [pair,ordered_set q a]
      simp only [mem_insert,mem_union,mem_singleton] at hi ⊢
      tauto
    refine paired_final U inj _ _ x y ht b.live shape.target sub stay
      _ _ diff (off a) (off (!a)) lanes _ shape.live
      (by rw [shape.pend,pair]; rfl) (fun d => sampleFee k j d * carryAt k j b d) _ pos a ?_
    intro d hd
    rw [same d hd]
    exact mul_le_mul_of_nonneg_right
      (crowd_pair k p coarse b hj x shape.target q pair (j-1) (by omega) d hd) pos

#print axioms terminal_sum
end Ranked
end StopCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
