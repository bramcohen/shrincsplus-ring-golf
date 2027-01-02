import Uniform2754OrdinaryHistoryProbePickLocal
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

section
section
section
section
section
namespace Seam.PhysicalSum
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired

open Pool Pool.BidRow
variable {N X I : Type} {p : X → Path} {w : Path} {q : Vector11} {n : ℕ}

open Reentry.Uniform2754.HighSource.Rolling
variable [Fintype N] [DecidableEq N]


open Assignment
variable {H D : Type} [Fintype H] [DecidableEq H] [Fintype D]
  {start : H → Choice} {b : H → Run} {A B : Chart}


def sliceCost (v : Vector11 → ℚ) (C : N → Center.Row p w) (q : Vector11)
    (T : Fin n → Finset X) :=
    ∑ z : SampleIndex × (N → Rim.Draw Vector11), (Pool.scale 0 * Rim.drawMass v z.2) *
      ∑ x ∈ Center.pool C,
      ∑ y ∈ Fintype.piFinset (fun k => (T k ×ˢ (univ : Finset PhysicalRanks.Column)) ×ˢ
           (univ : Finset Vector11)),
        (∏ k, v (y k).2 / 1020) *
        (if labeled (routed (futureRouting q) z.1)
          (fun u => (z.2 u).1) (fun u => (z.2 u).2)
          p (Pool.target (futureTargets w q) z.1) x
          (fun k => ((y k).1.1,(y k).1.2,(y k).2)) then (1:ℚ) else 0)

theorem fixedCost (v : Vector11 → ℚ) (C : N → Center.Row p w)
    (a : Fin n → BidRow I p w q) (i : Fin n → I) (T : Fin n → Finset X)
    (same : ∀ k,(a k).pool (i k)=T k) :
    fixed v C a i = (∏ k,(a k).pay (i k)) * sliceCost v C q T := by
  unfold fixed fields sliceCost
  simp only [same,mul_sum]
  apply sum_congr rfl
  intro z _
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  have hr : (fun k => PhysicalSum.read (zipAtoms i y k)) =
      (fun k => ((y k).1.1,(y k).1.2,(y k).2)) := rfl
  rw [hr]
  simp only [PhysicalSum.fee,zipAtoms,mul_div_assoc,prod_mul_distrib,mul_assoc]
  rw [mul_left_comm (Rim.drawMass v z.2) (∏ k,(a k).pay (i k)),
      mul_left_comm (Pool.scale 0) (∏ k,(a k).pay (i k))]
  all_goals first | rfl | (congr 6 <;> apply Subsingleton.elim)

end Seam.PhysicalSum
end

namespace Seam.PhysicalSum
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired

open Pool Pool.BidRow
variable {N X I : Type} {p : X → Path} {w : Path} {q : Vector11} {n : ℕ}

open Reentry.Uniform2754.HighSource.Rolling
variable [Fintype N] [DecidableEq N]


open Assignment
variable {H D : Type} [Fintype H] [DecidableEq H] [Fintype D]
  {start : H → Choice} {b : H → Run} {A B : Chart}


def pathJob (v : Vector11 → ℚ) (C : N → Center.Row p w) (q : Vector11)
    (labels : Fin n → H) (L : (D ↪ H) → H → Finset X)
    (pay : (D ↪ H) → ℚ) : Job D H := fun u i e =>
  pay u * sliceCost v C q (fun k => Wide.pairBox p (L u) w (i,e) (labels k))

theorem packetPaths (v : Vector11 → ℚ) (low : ∀ j,0 ≤ v j)
    (C : N → Center.Row p w) (a : Fin n → BidRow PairBid p w q) (labels : Fin n → H)
    (L : (D ↪ H) → H → Finset X) (pay : (D ↪ H) → ℚ) (y : Named D A.D B.D start b)
    (early : ∀ i,∃ k,labels k=(Assignment.front start b y).2 i)
    (late : ∀ i,∃ k,labels k=back start b y i)
    (member : ∀ e ∈ picks A B,∀ k,
      projected (A:=A) (B:=B) (Assignment.front start b y).2 (back start b y) labels e k ∈ (a k).choices)
    (pools : ∀ k d,(a k).pool d =
      Wide.pairBox p (L (Assignment.front start b y).1) w (Assignment.clip start b y d) (labels k))
    (paid : ∀ e ∈ picks A B,
      (∏ k,(a k).pay (projected (A:=A) (B:=B) (Assignment.front start b y).2
        (back start b y) labels e k)) = pay (Assignment.front start b y).1) :
    packet start b A B (pathJob v C q labels L pay) y ≤ direct v C a := by
  apply packetDirect v low C a labels _ y early late member
  intro e he
  let u := Assignment.front start b y
  let o := Assignment.both start b y e.1 e.2
  let i := projected (A:=A) (B:=B) u.2 (back start b y) labels e
  let T := fun k => Wide.pairBox p (L u.1) w o (labels k)
  have same (k) : (a k).pool (i k)=T k := by
    rw [pools]
    exact clipBox start b y p (L u.1) w e.1 e.2 (labels k)
  apply le_of_eq
  symm
  exact (fixedCost v C a i T same).trans (congrArg (· * sliceCost v C q T) (paid e he))

end Seam.PhysicalSum
end

namespace Seam.PhysicalSum
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired

open Pool Pool.BidRow
variable {N X I : Type} {p : X → Path} {w : Path} {q : Vector11} {n : ℕ}

open Reentry.Uniform2754.HighSource.Rolling
variable [Fintype N] [DecidableEq N]


theorem swapSuffix (e : Equiv.Perm (Fin n)) (r : Ranks Vector11)
    (c : N → PhysicalRanks.Column) (j : N → Vector11) (p : X → Path) (w : Path)
    (x : N → X) (y : Fin n → Blend.Draw X Vector11) :
    labeled r c j p w x (y ∘ e) ↔ labeled r c j p w x y := by
  let f : N ⊕ Fin n → N ⊕ Fin n := Sum.map id e
  have onto : Function.Surjective f := by
    rintro (i|i)
    · exact ⟨.inl i,rfl⟩
    obtain ⟨k,rfl⟩ := e.surjective i
    exact ⟨.inr k,rfl⟩
  have lift {A : Type} (a : N → A) (b : Fin n → A) :
      (Sum.elim a b) ∘ f = Sum.elim a (b ∘ e) := by
    funext i
    cases i <;> rfl
  have h := relabel onto r
    (Sum.elim (fun i => completePath (p (x i)) (c i))
      (fun i => completePath (p (y i).1) (y i).2.1))
    (Sum.elim c (fun i => (y i).2.1))
    (Sum.elim j (fun i => (y i).2.2)) w
  rw [lift,lift,lift] at h
  exact h

theorem swapCost (v : Vector11 → ℚ) (C : N → Center.Row p w) (q : Vector11)
    (T : Fin n → Finset X) (e : Equiv.Perm (Fin n)) :
    sliceCost v C q (T ∘ e) = sliceCost v C q T := by
  unfold sliceCost
  apply sum_congr rfl
  intro z _
  apply congrArg ((Pool.scale 0 * Rim.drawMass v z.2) * ·)
  apply sum_congr rfl
  intro x _
  symm
  refine sum_bij (fun y _ => y ∘ e) ?_ ?_ ?_ ?_
  · intro y hy
    exact Fintype.mem_piFinset.mpr (fun i => Fintype.mem_piFinset.mp hy (e i))
  · intro y _ t _ h
    exact funext (fun i => by obtain ⟨k,rfl⟩ := e.surjective i; exact congrFun h k)
  · intro y hy
    refine ⟨y ∘ e.symm,Fintype.mem_piFinset.mpr ?_,by simp [Function.comp_def]⟩
    intro i
    simpa only [Function.comp_apply,e.apply_symm_apply] using Fintype.mem_piFinset.mp hy (e.symm i)
  intro y _
  apply congrArg₂ (· * ·)
  · exact (Equiv.prod_comp e (fun k => v (y k).2 / 1020)).symm
  exact if_congr (swapSuffix e (routed (futureRouting q) z.1)
    (fun u => (z.2 u).1) (fun u => (z.2 u).2)
    p (Pool.target (futureTargets w q) z.1) x
    (fun k => ((y k).1.1,(y k).1.2,(y k).2))).symm rfl rfl

end Seam.PhysicalSum
end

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

end Seam.Pool
end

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

end Seam.Pool
end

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

end Seam.Pool
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
