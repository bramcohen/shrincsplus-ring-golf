import Uniform2752LocalFourFee
import Uniform2754ChainRimDirect

/-! Statement and proofs; built by the lead before landing.

LocalFour section 4, first step: the panel bound for the second fee. `fees1At` lists `fee1` in the
booking order chosen for each assignment, `Charges1` says that panels with these fees exist with
posted total at most `v`, and `chargesBound1` gives `best1 ≤ v`; the proof is that of
`terminalBest` with `fee1` in place of `unitFee`. -/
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

#print axioms chargesBound1
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
