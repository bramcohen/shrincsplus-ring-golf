import Uniform2754OrdinaryHistoryProbePickCertified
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


open Signed Reentry.Uniform2754.HighSource.Rolling
def item {D : Type} [Fintype D] (root : (D ↪ H) → Option H) (score : (D ↪ H) → H → ℕ)
    (early late : Chart) :=
  ∑ y : Named D early.D late.D r b,(∏ i,(a.centers i).M) *
    mix (wholeList (a.batchRow d q0 root score early late y (Equiv.refl _)))
      (rateTable (Fintype.card a.Live)) 0

def nearItems : Board H := fun _ (t : Scored H) =>
  a.item (D:=t.D) d q0 (fun _ => none) (fun v => t.apply v (fun _ => 0))

def farItems : Board H := fun _ (t : Scored H) =>
  a.item (D:=Unit ⊕ t.D) d q0 (fun v => some ((separate v).1 ()))
    (fun v => t.apply (separate v).2 (fun _ => 0))

theorem itemized :
    a.PricedMenus d q0 m (a.nearItems d q0) (a.farItems d q0) := by
  constructor <;> intro x t A B _
  · exact Accepted.itemized (fun _ => Equiv.refl _) le_rfl
  exact Accepted.itemized (fun _ => Equiv.refl _) le_rfl

theorem unconditional (size : Fintype.card H ≤ 78)
    (prior : ∀ i,Wide.History2754.Witness.before (r i) d)
    (hq : Fintype.card H ≤ Q) (valid : Wave.valid Q z)
    (R : Finset (H → X)) (sub : R ⊆ Fintype.piFinset a.Z) :
    mean2 (fun y t => ∑ x ∈ R,Wide.History2754.Witness.verifiedSuffix d
      (futurePath w y t false false) m (p ∘ x)) ≤
        figure (r:=r) (b:=b) d Q z m s (a.nearItems d q0) (a.farItems d q0) :=
  a.certified d q0 Q z m s size (a.itemized d q0 m) prior hq valid R sub

#print axioms unconditional
end BatchData
end Seam.Pool
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
