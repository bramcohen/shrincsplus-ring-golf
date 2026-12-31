import Uniform2754OrdinaryHistoryProbePickPoint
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
structure BatchData (p : X → Path) (w : Path) (r : H → Choice) (b : H → Run) where
 u : ℕ
 key : X → Fin u
 S : H → Finset X
 V : H → Finset X
 Z : H → Finset X
 g : H → Status
 M : H → ℚ
 A : H → ℚ
 N : H → ℚ
 hu : Width u
 hw : (w.site 0).val < u
 old : ∀ j,Paired.History p key w (S j) 7 (M j) (g j)
 sv : ∀ j,V j ⊆ S j
 nv : ∀ j,(V j).Nonempty
 sz : ∀ j,Z j ⊆ V j
 nz : ∀ j,(Z j).Nonempty
 mv : ∀ j,∀ y ∈ V j,Choice.Matches (p y) w 28 (r j)
 mz : ∀ j,∀ y ∈ Z j,Models (p y) w 32 (b j)
 mid : ∀ j,Paired.History p key w (V j) 8 (A j) (afterwards 7 g defer r j)
 next : ∀ j,Paired.History p key w (Z j) 9 (N j)
  (Wide.plainAfter (afterwards 7 g defer r) 8 b (fun _ => true) j)
namespace BatchData
variable (a : BatchData p w r b)
def v := Wide.plainAfter (afterwards 7 a.g defer r) 8 b (fun _ => true)
abbrev Away := {j : H // ¬(a.v j).live=true}
end BatchData
end Seam.Pool
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
