import Uniform2754OrderedStartRows
import Uniform2754CompleteMix
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 18000
set_option Elab.async false

namespace Forest.Physical.Start
open Coins Coins.Account Coins.Account.CarrierEncode
open Paired PhysicalRanks Paths Coins.Account.CarrierPaid Coins.Account.CarrierFits
open Coins.Account.CarrierAlign Coins.Account.CarrierValid Coins.Account.CarrierFirst
open Coins.Account.CarrierEvent
open HighSource.Return.OrbitBill

open _root_.Short2755.Primary.RootGame.Alias29 (Site)


namespace Seeds
attribute [local irreducible] family
open HighSource.Rolling Coins.Account.Colors Coins.Account.CarrierTapePaid
open Coins.Account.CarrierClose Coins.Account.CarrierSupply Coins.Account.CarrierRolled
open Coins.Account.CarrierAccept
variable {k : Fin 3} {j n q f : ℕ} {J : Type} [Fintype J]


open Seam.PhysicalSum

def rates (s : ℕ) (d : Fin n → ℕ) (A : Fin n → ℚ) (i : Fin n) : ℚ × ℚ :=
  (A i,A i * _root_.Uniform2754.OrderedStart.Pivot.base (s-d i))

/-- Each inactive lane costs at most the size of the owner's ticket
pool. An active lane also pays the site probability from its final mark. -/
theorem mixCap (hj : j < 26) (y : Site) (k : Fin 3)
    (P : Tape → Fin n → Ticket → Prop) (d : Fin n → ℕ)
    (L : ℕ → Rolling.Step) (F : ℕ → ℚ) (A : Fin n → ℚ)
    (counts : ∀ t i, ((_root_.Uniform2754.OrderedStart.Pivot.pool (P t i)).card : ℚ) ≤ A i)
    (cap : ∀ r ≤ n, degreeRate r (rawTable (censusDate j) L) ≤ F r) :
    rowRate (j+1) (censusDate j)
      (fun t i => density (censusDate j) (d i) (P t i))
      (fun t i => family k (j+1) (censusDate j) y (P t i)) L ≤
      Signed.mix (List.ofFn (rates (censusDate j) d A)) F 0 := by
  refine rowRate_cap _ _ _ _ _ _ _ ?_ ?_ cap
  · intro t i
    exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) (by positivity))
      (_root_.Uniform2754.OrderedStart.Pivot.baseNN _)
  intro t i
  have hs := (window hj).2.1
  constructor
  · have rep : ∀ r ∈ family k (j+1) (censusDate j) y (P t i),
        represented k (j+1) (censusDate j) y (P t i) r := fun _ h => memFamily.mp h
    exact (Nat.cast_le.mpr ((card_le_card inter_subset_left).trans
      (sizeBound (by omega) rep))).trans (counts t i)
  change density (censusDate j) (d i) (P t i) * 2^46 ≤
    A i * _root_.Uniform2754.OrderedStart.Pivot.base (censusDate j-d i)
  unfold density
  rw [mul_right_comm,div_mul_cancel₀ _ (by positivity)]
  exact mul_le_mul_of_nonneg_right (counts t i) (_root_.Uniform2754.OrderedStart.Pivot.baseNN _)

#print axioms Seeds.mixCap
end Seeds
end Forest.Physical.Start
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
