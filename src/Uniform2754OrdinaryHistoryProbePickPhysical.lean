import Uniform2754OrdinaryHistoryProbePickRows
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
variable {D W : Type} [Fintype D] [Fintype W] [DecidableEq W] {n : ℕ}

theorem localRealization (early late : Chart) (y : Named D early.D late.D r b) (v0 : Vector11)
    (L0 : (D ↪ H) → H → Finset X) (hu : Width u) (hw : (w.site 0).val < u)
    (old : ∀ j,Paired.History p key w (S j) 7 (M j) (g j))
    (sv : ∀ j,V j ⊆ S j) (_nv : ∀ j,(V j).Nonempty)
    (sz : ∀ j,Z j ⊆ V j) (nz : ∀ j,(Z j).Nonempty) (sl : ∀ j,L0 (Assignment.front r b y).1 j ⊆ Z j)
    (mv : ∀ j,∀ y ∈ V j,Choice.Matches (p y) w 28 (r j))
    (mz : ∀ j,∀ y ∈ Z j,Models (p y) w 32 (b j))
    (mid : ∀ j,Paired.History p key w (V j) 8 (A j) (afterwards 7 g defer r j))
    (next : ∀ j,Paired.History p key w (Z j) 9 (N j)
      (Wide.plainAfter (afterwards 7 g defer r) 8 b (fun _ => true) j))
    (B : H → Option Wide.Ticket → Bool → ℚ)
    (selected : ∀ j ∈ firstOwners r b y,SelectedGroup p w (L0 (Assignment.front r b y).1 j) u (g j) (M j) (N j) (B j))
    (v : Vector11 → ℚ) (low : ∀ j,0 ≤ v j) (C : W → Center.Row p w)
    (labels : Fin n → H) (e : Equiv.Perm (Fin n))
    (outside : ∀ k,(Wide.plainAfter (afterwards 7 g defer r) 8 b (fun _ => true) (labels k)).live=false)
    (onto : ∀ j,(Wide.plainAfter (afterwards 7 g defer r) 8 b (fun _ => true) j).live=false →
      ∃ k,labels k=j)
    (weight : Fin n → ℚ) (nonneg : ∀ k,0 ≤ weight k) (pay : (D ↪ H) → ℚ)
    (paid : ∏ k,weight k = pay (Assignment.front r b y).1) :
    packet r b early late (pathJob v C v0 labels L0 pay) y ≤
      PhysicalSum.direct v C (fun k => BidRow.localRow early late y v0 hu hw old sv _nv sz nz sl mv mz mid next
        B selected (labels (e k)) (outside (e k)) (weight (e k)) (nonneg (e k))) := by
  have move : pathJob v C v0 labels L0 pay = pathJob v C v0 (labels ∘ e) L0 pay := by
    funext u i t
    exact congrArg (pay u * ·) (swapCost v C v0 (fun k =>
       Wide.pairBox p (L0 u) w (i,t) (labels k)) e).symm
  have hit (j) (h : j ∈ eligibleLate b) : ∃ k,(labels ∘ e) k=j := by
    obtain ⟨l,hl⟩ := onto j (darkAway mz nz next j h)
    obtain ⟨k,rfl⟩ := e.surjective l
    exact ⟨k,hl⟩
  rw [move]
  refine packetPaths (A:=early) (B:=late) (q:=v0) v low C (fun k => BidRow.localRow early late y v0 hu hw old sv _nv sz nz sl mv mz mid next
        B selected (labels (e k)) (outside (e k)) (weight (e k)) (nonneg (e k))) (labels ∘ e) L0 pay y ?_ ?_ ?_ ?_ ?_
  · intro i
    exact hit _ (commonSub r b (y.1 (.inr i)).property)
  · intro i
    exact hit _ (acceptsLate r b y i)
  · intro d hd k
    exact mem_image_of_mem (fun x : Pick early late => atOwner (Assignment.both r b y x.1 x.2) (labels (e k))) hd
  · exact fun _ _ => rfl
  · exact fun _ _ => (Equiv.prod_comp e weight).trans paid

#print axioms localRealization
end Seam.Pool
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
