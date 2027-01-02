import Uniform2752LocalFourFee
import Uniform2754ChainRimDirect
import Uniform2754ChainRimPlans
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
noncomputable section
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open Pool Pool.BatchData Assignment Bands Bands.Cohorts
open scoped Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000

variable {H : Type} [Fintype H] [DecidableEq H] (d : Fin 4)
    {D : Type} [Fintype D] [DecidableEq D] (root : (D ↪ H) → Option H)
    (score : (D ↪ H) → H → ℕ) (early late : Chart)
    (u : ℕ) (g : H → Status) (r : H → Choice) (b : H → Run)

def fees1At (order : namedRows D early late r b → bookings g r b)
    (y : namedRows D early late r b) (i : Fin (Fintype.card (darkLabels g r b))) :=
  Pool.BatchData.fee1 d root score early late u g r b y
    ((Fintype.equivFin (darkLabels g r b)).symm (order y i)).val

def Charges1 (v : ℚ) : Prop :=
  ∃ (order : namedRows D early late r b → bookings g r b)
    (P : Finset late.D → ℕ → ℚ),
    (∀ B : Finset late.D,∀ r0 ∈ range (Fintype.card (D ⊕ early.D)+1),
      feasible (Fintype.card (D ⊕ early.D)) (Fintype.card late.D) B.card
        (Assignment.common r b).card (Assignment.extra r b).card r0 →
      Panel (Fintype.card H) (Fintype.card {j : H // BatchData.active g r b j})
        (fees1At d root score early late u g r b order) B r0 (P B r0)) ∧
    (∑ i ∈ range 4, postedPart (Fintype.card (D ⊕ early.D)) (Fintype.card late.D)
        (Assignment.common r b).card (Assignment.extra r b).card P i) ≤ v

theorem terminalBest1 (size : Fintype.card H ≤ 28)
    (order : namedRows D early late r b → bookings g r b)
    (P : Finset late.D → ℕ → ℚ)
    (limit : ∀ B : Finset late.D,∀ r0 ∈ range (Fintype.card (D ⊕ early.D)+1),
      feasible (Fintype.card (D ⊕ early.D)) (Fintype.card late.D) B.card
        (Assignment.common r b).card (Assignment.extra r b).card r0 →
      Panel (Fintype.card H) (Fintype.card {j : H // BatchData.active g r b j})
        (fees1At d root score early late u g r b order) B r0 (P B r0)) :
    best1 d root score early late u g r b ≤ ∑ i ∈ range 4,
      postedPart (Fintype.card (D ⊕ early.D)) (Fintype.card late.D)
        (Assignment.common r b).card (Assignment.extra r b).card P i := by
  apply (best1Iff d root score early late u g r b _).mp
  refine ⟨order,?_⟩
  have small : Fintype.card (darkLabels g r b) ≤ Fintype.card H :=
    Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  have count : Fintype.card {j : H // BatchData.active g r b j} + Fintype.card (darkLabels g r b) ≤ 28 := by
    unfold darkLabels
    rw [Fintype.card_subtype_compl]
    have := Fintype.card_subtype_le (BatchData.active g r b)
    omega
  have t := terminal small size (Fintype.card {j : H // BatchData.active g r b j}) count
    (fees1At d root score early late u g r b order) P
    (fun B r0 hr h => limit B r0 hr (by simpa only [Fintype.card_coe] using h))
  simp only [Fintype.card_coe] at t
  exact t

theorem chargesBound1 (size : Fintype.card H ≤ 28) {v : ℚ}
    (paid : Charges1 d root score early late u g r b v) :
    best1 d root score early late u g r b ≤ v := by
  obtain ⟨order,P,limit,p⟩ := paid
  exact (terminalBest1 d root score early late u g r b size order P limit).trans p
end
noncomputable section
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Assignment Pool Pool.BidRow Signed
open scoped Classical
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
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
