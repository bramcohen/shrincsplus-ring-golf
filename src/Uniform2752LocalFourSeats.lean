import Uniform2752LocalFourCharges
import Uniform2754ChainRimPlans

/-! Statement and proofs; built by the lead before landing.

LocalFour section 4, second step: `fromSeats1` is `fromSeats` with `fee1` in place of `unitFee`.
If every feasible block has a local plan for the seat fees `fee1` and the posted total is at most
`v`, then `Charges1` holds, hence `best1 ≤ v` by `chargesBound1`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Assignment Pool Pool.BidRow Signed
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000

section
open Pool.BatchData Reentry.Partial.Flex.Wide.History2754.Witness

variable {H : Type} [Fintype H] [DecidableEq H] (d : Fin 4)
    {D' : Type} [Fintype D'] [DecidableEq D'] (root : (D' ↪ H) → Option H)
    (score : (D' ↪ H) → H → ℕ) (early late : Chart)
    (u : ℕ) (g : H → Status) (r : H → Choice) (b : H → Run)

theorem fromSeats1 (hq : Fintype.card H ≤ 28) (P : Finset late.D → ℕ → ℚ) {v : ℚ}
    (plans : ∀ B : Finset late.D,∀ r0 ∈ range (Fintype.card (D' ⊕ early.D)+1),
      feasible (Fintype.card (D' ⊕ early.D)) (Fintype.card late.D) B.card
        (Assignment.common r b).card (Assignment.extra r b).card r0 →
      LocalPlan (Fintype.card H) (Fintype.card {j : H // BatchData.active g r b j})
        (fun (y : namedRows D' early late r b) (j : darkLabels g r b) =>
          Pool.BatchData.fee1 d root score early late u g r b y j.val) B r0 (P B r0))
    (sum : (∑ i ∈ range 4, postedPart (Fintype.card (D' ⊕ early.D)) (Fintype.card late.D)
        (Assignment.common r b).card (Assignment.extra r b).card P i) ≤ v) :
    Charges1 d root score early late u g r b v := by
  obtain ⟨ord,checks⟩ := allPanels (D:=D' ⊕ early.D) (G:=late.D)
    (N:=↥(Assignment.common r b)) (W:=↥(Assignment.extra r b)) (J:=darkLabels g r b)
    (c:=Fintype.card {j : H // BatchData.active g r b j}) (P:=P)
    (a:=fun y j => Pool.BatchData.fee1 d root score early late u g r b y j.val) hq (by
      simpa only [Fintype.card_coe] using plans)
  refine ⟨ord,P,?_,sum⟩
  intro B r0 hr h
  exact checks B r0 hr (by simpa only [Fintype.card_coe] using h)
end
#print axioms fromSeats1
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
