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

def demandRep (g : ℕ) := if g=0 then 0 else if g=1 then 6 else 13

theorem penalty_mem (h : ℕ) : CompletePolicy.penalty h ∈ range 3 := by
  unfold CompletePolicy.penalty
  split_ifs <;> decide

theorem penalty_rep (h : ℕ) :
    CompletePolicy.penalty (demandRep (CompletePolicy.penalty h)) = CompletePolicy.penalty h := by
  by_cases a : h ≤ 5
  · simp [demandRep,CompletePolicy.penalty,a]
  by_cases b : h ≤ 12 <;> simp [demandRep,CompletePolicy.penalty,a,b]

def ByPenalty (B : SlotNumbers) :=
  ∀ d h, B d h = B d (demandRep (CompletePolicy.penalty h))

theorem slot_penalty (V r q f : ℕ) :
    ByPenalty (slotGrid V r q f (CompletePolicy.defaultPolicy q)) := by
  intro d h
  have e : CompletePolicy.defaultPolicy q d (demandRep (CompletePolicy.penalty h)) =
      CompletePolicy.defaultPolicy q d h := by
    funext t u j r g
    simp only [CompletePolicy.defaultPolicy,penalty_rep]
  funext o j a t m
  simp only [slotGrid,e]

theorem penalty_sum {B : SlotNumbers} (hb : ByPenalty B)
    (d h o j a r : ℕ) (m : CarrierFinite.Mask) (v : ℕ) :
    v * B d h o j a r m = ∑ g ∈ range 3,
      (if CompletePolicy.penalty h=g then v else 0) * B d (demandRep g) o j a r m := by
  rw [sum_eq_single_of_mem _ (penalty_mem h)]
  · rw [if_pos rfl,hb d h]
  intro g _ ne
  rw [if_neg (Ne.symm ne),zero_mul]

#print axioms slot_penalty

end Coins.Account.CarrierEncode
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
