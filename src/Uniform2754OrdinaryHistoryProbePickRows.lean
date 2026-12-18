import Uniform2754OrdinaryHistoryProbePickAway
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



open Assignment
variable {D : Type} [Fintype D] {early late : Chart}
def palette (r : H → Choice) (b : H → Run) (early late : Chart)
    (y : Named D early.D late.D r b) (j : H) : Finset PairBid :=
  (picks early late).image (fun e => atOwner (Assignment.both r b y e.1 e.2) j)

def BidRow.localRow (early late : Chart) (y : Named D early.D late.D r b) (v0 : Vector11) (hu : Width u) (hw : (w.site 0).val < u)
    (old : ∀ j,Paired.History p key w (S j) 7 (M j) (g j))
    (sv : ∀ j,V j ⊆ S j) (_nv : ∀ j,(V j).Nonempty)
    (sz : ∀ j,Z j ⊆ V j) (nz : ∀ j,(Z j).Nonempty) (sl : ∀ j,L j ⊆ Z j)
    (mv : ∀ j,∀ y ∈ V j,Choice.Matches (p y) w 28 (r j))
    (mz : ∀ j,∀ y ∈ Z j,Models (p y) w 32 (b j))
    (mid : ∀ j,Paired.History p key w (V j) 8 (A j) (afterwards 7 g defer r j))
    (next : ∀ j,Paired.History p key w (Z j) 9 (N j)
      (Wide.plainAfter (afterwards 7 g defer r) 8 b (fun _ => true) j))
    (B : H → Option Wide.Ticket → Bool → ℚ)
    (selected : ∀ j ∈ firstOwners r b y,SelectedGroup p w (L j) u (g j) (M j) (N j) (B j))
    (j : H) (away : (Wide.plainAfter (afterwards 7 g defer r) 8 b (fun _ => true) j).live=false)
    (pay : ℚ) (low : 0 ≤ pay) :
    BidRow PairBid p w v0 :=
  let v := Wide.plainAfter (afterwards 7 g defer r) 8 b (fun _ => true)
  BidRow.owner v0 hu hw old sv _nv sz nz sl mv mz mid next (firstOwners r b y) B selected
    (Assignment.clip r b y) (clipEarly r b y) (clipLate r b y) j
    (palette r b early late y j) (fun _ => pay) (fun _ _ => low)
    (fun t => N j * preciseRates (firstOwners r b y) v u B (Assignment.clip r b y t) j false)
    (fun _ => ownerAway _ v j away _) (fun _ => le_rfl)

#print axioms BidRow.localRow
end Seam.Pool
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
