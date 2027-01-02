import Uniform2754OrdinaryHistoryProbePickShelf
import Uniform2754OrdinaryHistoryProbePickPerm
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
section
section
variable {H X : Type} [Fintype H] [DecidableEq H] [DecidableEq X] {q z : ℕ}
    {r : H → Choice} {b : H → Run} {w : Path} {m : Paired.Mask} {d : Fin 4}
    {Z : H → Finset X} {P : Finset (H → X)} {p : X → Path}

variable {u : ℕ} {key : X → Fin u} {S V L : H → Finset X}
    {g : H → Status} {M A N : H → ℚ}



open Assignment
theorem darkAway {v : H → Status}
    (mz : ∀ j,∀ y ∈ Z j,Models (p y) w 32 (b j)) (nz : ∀ j,(Z j).Nonempty)
    (next : ∀ j,Paired.History p key w (Z j) 9 (N j) (v j))
    (j : H) (h : j ∈ eligibleLate b) : (v j).live=false := by
  obtain ⟨x,hx⟩ := nz j
  apply Bool.eq_false_iff.mpr
  intro live
  have e := ((next j).1 x hx).mpr live
  have atEnd := (Reentry.sameCenter (p x) w 32 (3+1)).mpr e
  rw [←Reentry.carry,(mz j x hx).2 3 (by decide),(show b j=.dark from (mem_filter.mp h).2)] at atEnd
  contradiction

theorem ownerAway (U : Finset H) (v : H → Status) (j : H) (h : (v j).live=false)
    (o : Wide.Bids H) : (names U v o j).live=false := by
  unfold names
  split
  · rfl
  cases e : o.1 j <;> cases f : o.2 j <;>
    simp [Wide.pairStatus,Wide.nameAfter,Flex.normalize,h] <;> rfl
end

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
end

section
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
end

variable {H X : Type} [Fintype H] [DecidableEq H] [DecidableEq X] {q z : ℕ}
    {r : H → Choice} {b : H → Run} {w : Path} {m : Paired.Mask} {d : Fin 4}
    {Z : H → Finset X} {P : Finset (H → X)} {p : X → Path}

variable {u : ℕ} {key : X → Fin u} {S V L : H → Finset X}
    {g : H → Status} {M A N : H → ℚ}



def poolAt (p : X → Path) (w : Path) (d : Fin 4) (Z : H → Finset X)
    (root : Option H) (V : Finset H) (score : H → ℕ) (j : H) :=
  if j ∈ V then (Z j).filter fun x =>
    if root=some j then markAt (p x) w (28+d.val) 0 0
    else scoreHit (p x) w d root.isSome (score j)
  else Z j

def offerAt (u : ℕ) (g : H → Status) (d : Fin 4) (M N : H → ℚ)
    (root : Option H) (score : H → ℕ) (j : H) (o : Option Wide.Ticket) (y : Bool) :=
  M j * (if root=some j then rootRate u (g j) d o y
    else scoreRate u (g j) d root.isSome (score j) o y) / N j

theorem poolSmaller (root : Option H) (V : Finset H) (score : H → ℕ) (j : H) :
    poolAt p w d Z root V score j ⊆ Z j := by
  unfold poolAt
  split
  · exact filter_subset _ _
  exact Subset.rfl

theorem poolSelected (hu : Width u) (hw : (w.site 0).val < u)
    (v : H → Status) (nz : ∀ j,(Z j).Nonempty)
    (next : ∀ j,Paired.History p key w (Z j) 9 (N j) (v j))
    (g : H → Status) (M : H → ℚ) (d : Fin 4)
    (root : Option H) (V : Finset H) (score : H → ℕ) (j : H) (hj : j ∈ V) :
    SelectedGroup p w (poolAt p w d Z root V score j) u (g j) (M j) (N j)
      (offerAt u g d M N root score j) := by
  have pos : 0 < N j := lt_of_lt_of_le
    (Nat.cast_pos.mpr (card_pos.mpr (nz j))) (Paired.totalHistory hu hw (next j))
  refine ⟨d,?_⟩
  unfold poolAt
  rw [if_pos hj]
  by_cases h : root=some j
  · left
    refine ⟨fun a ha => ?_,fun o y => ?_⟩
    · simpa only [if_pos h] using (mem_filter.mp ha).2
    rw [offerAt,if_pos h,mul_comm (N j),div_mul_cancel₀ _ pos.ne']
  right
  refine ⟨root.isSome,score j,fun a ha => ?_,fun o y => ?_⟩
  · simpa only [if_neg h] using (mem_filter.mp ha).2
  rw [offerAt,if_neg h,mul_comm (N j),div_mul_cancel₀ _ pos.ne']
end Seam.Pool
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
