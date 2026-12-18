import Uniform2754OrdinaryHistoryProbePickNetOwners
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam.Pool
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.Tree
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling

open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired
open Reentry.Partial.Flex.Wide.History2754
variable {H X : Type} [Fintype H] [DecidableEq H] [DecidableEq X] {q z : ℕ}
    {r : H → Choice} {b : H → Run} {w : Path} {m : Paired.Mask} {d : Fin 4}
    {Z : H → Finset X} {P : Finset (H → X)} {p : X → Path}

variable {u : ℕ} {key : X → Fin u} {S V L : H → Finset X}
    {g : H → Status} {M A N : H → ℚ}



open Assignment PhysicalSum
namespace BatchData
variable (a : BatchData p w r b) (d : Fin 4) (q0 : Vector11)

open Wide.History2754.Witness.Discount (Selection)
open Wide.History2754.Draws
variable (Q z : ℕ) (m : Paired.Mask) (s : Selection)

open Signed

variable {D : Type} [Fintype D] [DecidableEq D] (root : (D ↪ H) → Option H)
    (score : (D ↪ H) → H → ℕ) (early late : Chart)

def numericList (u : ℕ) (g : H → Status) (y : Named D early.D late.D r b)
    (order : bookings g r b) :=
  let label (i : Fin (Fintype.card (darkLabels g r b))) :=
    ((Fintype.equivFin (darkLabels g r b)).symm (order i)).val
  (netList true (fun i => unitFee d root score early late y u g (label i)))

theorem groupedNumeric (u : ℕ) (g0 : H → Status) (start : H → Choice) (run : H → Run) (value : ℚ)
    (order : Named D early.D late.D start run → bookings g0 start run)
    (g : (D ⊕ early.D) → Cost) (L : List (D ⊕ early.D)) (h : L.Nodup) (all : L.toFinset=univ)
    {m : (↥(Assignment.common start run)) → ℚ} {z : (↥(Assignment.common start run)) → ℕ} {cs : List Assignment.Block} (part : Partition m z univ cs)
    (R : Finset late.D → ℕ → ℕ → List (ℚ × ℚ))
    (proof : ∀ B : Finset late.D,∀ r ∈ range (Fintype.card (D ⊕ early.D)+1),
      ∀ x ∈ Assignment.rows (univ : Finset (D ⊕ early.D)) (↥(Bᶜ)) (↥B) (↥(Assignment.common start run)) (↥(Assignment.extra start run)) r,∃ K : List (ℚ × Cost),
      List.Forall₂ Covers (numericList d root score early late u g0 (Assignment.pack B x) (order (Assignment.pack B x))) K ∧
      (K.map Prod.snd).Perm (Assignment.keep g (earlyShared x) L ++ R B r (∑ j ∈ support x,z j)) ∧
      (K.map Prod.fst).prod = ((∏ j ∈ support x,m j)*Assignment.paid g (earlyShared x) L))
    (valueOK : (∑ B : Finset late.D,∑ r ∈ range (Fintype.card (D ⊕ early.D)+1),
    mix (L.map g)
      (Assignment.bill (Fintype.card (D ⊕ early.D)) (Fintype.card late.D - B.card) B.card (Fintype.card (↥(Assignment.extra start run)))
        r cs (fun i k => mix (R B r k) (rateTable (Fintype.card {j : H // active g0 start run j})) i)) 0) ≤ value) :
    numericBound d root score early late u g0 start run value := by
  refine ⟨order,?_⟩
  exact (PhysicalSum.fullNet (Fintype.card {j : H // active g0 start run j})
    (fun x => numericList d root score early late u g0 x (order x))
    g L h all part R proof).trans valueOK

#print axioms groupedNumeric
end BatchData
end Seam.Pool
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
