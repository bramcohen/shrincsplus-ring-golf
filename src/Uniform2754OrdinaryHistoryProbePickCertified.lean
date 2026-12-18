import Uniform2754OrdinaryHistoryProbePickCertificate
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

theorem certified (size : Fintype.card H ≤ 78) {near far : Board H}
    (cert : a.PricedMenus d q0 m near far)
    (prior : ∀ i,Wide.History2754.Witness.before (r i) d) (hq : Fintype.card H ≤ Q) (valid : Wave.valid Q z)
    (R : Finset (H → X)) (sub : R ⊆ Fintype.piFinset a.Z) :
    mean2 (fun y t => ∑ x ∈ R,Wide.History2754.Witness.verifiedSuffix d
      (futurePath w y t false false) m (p ∘ x)) ≤
        figure (r:=r) (b:=b) d Q z m s near far := by
  refine le_trans ?_ (a.amountBound d q0 Q z m s size cert)
  exact PhysicalSum.physical (r:=r) d a.Z a.indexing a.centers q0 a.noDark
    (fun _ => rfl) Q z m s R sub prior hq valid
    (fun x hx j => a.mv j _ (a.sz j (Fintype.mem_piFinset.mp (sub hx) j)))
    (fun x hx j => a.mz j _ (Fintype.mem_piFinset.mp (sub hx) j))

#print axioms certified
end BatchData
end Seam.Pool
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
