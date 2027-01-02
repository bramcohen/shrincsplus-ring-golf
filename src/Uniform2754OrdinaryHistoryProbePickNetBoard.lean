import Uniform2754OrdinaryHistoryProbePickUnitScale
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
namespace Seam.Pool
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.Tree
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired
open Reentry.Partial.Flex.Wide.History2754
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000
section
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

abbrev active (g : H → Status) (r : H → Choice) (b : H → Run) (j : H) :=
  (Wide.plainAfter (afterwards 7 g defer r) 8 b (fun _ => true) j).live=true

abbrev darkLabels (g : H → Status) (r : H → Choice) (b : H → Run) :=
  {j : H // ¬ active g r b j}

abbrev bookings (g : H → Status) (r : H → Choice) (b : H → Run) :=
  Equiv.Perm (Fin (Fintype.card (darkLabels g r b)))

variable {D : Type} [Fintype D] [DecidableEq D] (root : (D ↪ H) → Option H)
    (score : (D ↪ H) → H → ℕ) (early late : Chart)

def numericFee (u : ℕ) (g : H → Status) (y : Named D early.D late.D r b)
    (order : bookings g r b) :=
  let label (i : Fin (Fintype.card (darkLabels g r b))) :=
    ((Fintype.equivFin (darkLabels g r b)).symm (order i)).val
  mix (netList true (fun i => unitFee d root score early late y u g (label i)))
    (rateTable (Fintype.card {j : H // active g r b j})) 0

def numericBound (u : ℕ) (g : H → Status) (r : H → Choice) (b : H → Run) (v : ℚ) :=
  ∃ sort : Named D early.D late.D r b → bookings g r b,
    ∑ y,numericFee d root score early late u g y (sort y) ≤ v

theorem numericAccepted (funded : a.Funded) {v : ℚ}
    (bd : numericBound d root score early late a.u a.g r b v) :
    a.Accepted d q0 root score early late ((∏ j,a.N j) * v) := by
  obtain ⟨sort,limit⟩ := bd
  exact a.netAccepted d q0 root score early late funded sort limit

#print axioms numericAccepted
end BatchData
end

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

structure NumericMenus (u : ℕ) (g : H → Status) (r : H → Choice) (b : H → Run)
    (near far : Board H) : Prop where
  plain : ∀ x (t : Scored H) A B,EligibleCharts (b:=b) d m x A B →
    numericBound (D:=t.D) d (fun _ => none)
      (fun v => t.apply v (fun _ => 0)) A B u g r b (near x t A B)
  shifted : ∀ x (t : Scored H) A B,EligibleCharts (b:=b) d m x A B →
    numericBound (D:=Unit ⊕ t.D) d (fun v => some ((separate v).1 ()))
      (fun v => t.apply (separate v).2 (fun _ => 0)) A B u g r b (far x t A B)

theorem normalizedBoards (funded : a.Funded) {near far : Board H}
    (cert : NumericMenus d m a.u a.g r b near far) {price : ℚ}
    (total : figure (r:=r) (b:=b) d Q z m s near far ≤ price) :
    ∃ l h : Board H,a.PricedMenus d q0 m l h ∧
      figure (r:=r) (b:=b) d Q z m s l h ≤ (∏ j,a.N j)*price := by
  let c := ∏ j,a.N j
  have pos : 0 ≤ c := prod_nonneg fun j _ => (a.endPositive j).le
  refine ⟨scaleBoard c near,scaleBoard c far,⟨?_,?_⟩,?_⟩
  · intro x t A B h
    exact a.numericAccepted d q0 _ _ A B funded (cert.plain x t A B h)
  · intro x t A B h
    exact a.numericAccepted d q0 _ _ A B funded (cert.shifted x t A B h)
  rw [figureScale _ _ _ _ _ _ _ pos]
  exact mul_le_mul_of_nonneg_left total pos

#print axioms normalizedBoards
end BatchData
end Seam.Pool
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
