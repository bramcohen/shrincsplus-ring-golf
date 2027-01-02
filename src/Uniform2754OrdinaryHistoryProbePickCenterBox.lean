import Uniform2754OrdinaryHistoryProbePickJoinLaw
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000
section
namespace Seam.PhysicalSum
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired

open Pool Pool.BidRow
variable {N X I : Type} {p : X → Path} {w : Path} {q : Vector11} {n : ℕ}

open Reentry.Uniform2754.HighSource.Rolling
variable [Fintype N] [DecidableEq N]


variable {H : Type} [Fintype H] [DecidableEq H] (e : N ⊕ Fin n ≃ H)
    (T : H → Finset X) (C : N → Center.Row p w)
    (cost : ∀ j,T (e (.inl j))=(C j).pool)

include cost in
theorem withinSlice (q : Vector11) (s : SampleIndex) :
    (∑ x ∈ Fintype.piFinset T,Reentry.avg fun u => Reentry.avg (suffixTarget w q (p ∘ x) s u)) =
      ∑ d : N → Rim.Draw Vector11,Rim.drawMass uniformRank d *
      ∑ x ∈ Center.pool C,∑ y ∈ outfits (fun j => T (e (.inr j))),
        (∏ k,uniformRank (y k).2 / 1020) * localValue s q w p d x y := by
  rw [uniformAtoms T (fun x => suffixTarget w q (p ∘ x) s)]
  let f := fun d : N → Rim.Draw Vector11 => fun x : N → X => fun y : Fin n → Rest X =>
    Rim.drawMass uniformRank d * ((∏ k,uniformRank (y k).2 / 1020) * localValue s q w p d x y)
  trans ∑ y ∈ outfits T,f (onCenter e y) (centerPaths e y) (onOther e y)
  · apply sum_congr rfl
    intro y _
    rw [splitMass e y,mul_assoc]
    exact congrArg (fun z => Rim.drawMass uniformRank (onCenter e y) *
      ((∏ k,uniformRank (onOther e y k).2 / 1020)*z)) (localValueEq s q w p e y)
  rw [byLabels]
  simp only [f,mul_sum,cost,Center.pool]

include cost in
theorem meanSlice (q : Vector11) :
    (Reentry.avg fun y : ↥(Tree.words 4) => Reentry.avg fun z : ↥(Tree.words 4) =>
       ∑ x ∈ Fintype.piFinset T,Wide.finalValue (futurePath w y z false false) (p ∘ x)) =
      sliceCost uniformRank C q (fun j => T (e (.inr j))) := by
  have cross {A B : Type} [Fintype A] (S : Finset B) (f : A → B → ℚ) :
      (Reentry.avg fun t => ∑ j ∈ S,f t j) = ∑ j ∈ S,Reentry.avg (fun t => f t j) := by
    unfold Reentry.avg
    rw [sum_comm,sum_div]
  conv_lhs =>
    enter [1,y]
    rw [cross]
  rw [cross]
  simp_rw [suffixAverage _ q]
  rw [sum_comm]
  unfold sliceCost
  conv_rhs => rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro s _
  rw [←mul_sum,withinSlice e T C cost]
  simp only [mul_sum,localValue,outfits,mul_assoc]

#print axioms meanSlice
end Seam.PhysicalSum
end

namespace Seam.Pool
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.Tree
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling

open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired
open Reentry.Partial.Flex.Wide.History2754
section
variable {H X : Type} [Fintype H] [DecidableEq H] [DecidableEq X] {q z : ℕ}
    {r : H → Choice} {b : H → Run} {w : Path} {m : Paired.Mask} {d : Fin 4}
    {Z : H → Finset X} {P : Finset (H → X)} {p : X → Path}

variable {u : ℕ} {key : X → Fin u} {S V L : H → Finset X}
    {g : H → Status} {M A N : H → ℚ}



open Full2754.Positive
theorem aheadFrame (w : Path) (y z : List Bool) (i : ℕ) (lo : i < 36) :
    Reentry.Partial.frame (futurePath w y z false false) i = Reentry.Partial.frame w i := by
  have h : (futurePath w y z false false).dir i = w.dir i := by
    simp only [futurePath,if_pos lo]
  simp only [Reentry.Partial.frame,Sibling,h,through36 _ _ _ _ _ _ lo.le]

theorem aheadKeep (w : Path) (y z : List Bool) (i : ℕ) (lo : i ≤ 32) (a : Path) (u : Wide.Ticket) :
    u.keeps i a (futurePath w y z false false) ↔ u.keeps i a w := by
  simp only [Wide.Ticket.keeps,inGroup,aheadFrame w y z (i+u.d.val) (by omega)]

theorem aheadPool (w : Path) (y z : List Bool) (d : Fin 4) (Z : H → Finset X)
    (root : Option H) (V : Finset H) (score : H → ℕ) :
    poolAt p (futurePath w y z false false) d Z root V score = poolAt p w d Z root V score := by
  funext j
  unfold poolAt
  by_cases h : j ∈ V
  · rw [if_pos h,if_pos h]
    ext a
    rw [mem_filter,mem_filter]
    simp only [scoreHit,stripHit,markAt,aheadFrame w y z (28+d.val) (by omega)]
  rw [if_neg h,if_neg h]

theorem aheadBox (w : Path) (y z : List Bool) (Z : H → Finset X) (o : Wide.Bids H) :
    Wide.pairBox p Z (futurePath w y z false false) o = Wide.pairBox p Z w o := by
  funext j
  simp only [Wide.pairBox,aheadKeep w y z 28 (by decide),aheadKeep w y z 32 le_rfl]
end

variable {H X : Type} [Fintype H] [DecidableEq H] [DecidableEq X] {q z : ℕ}
    {r : H → Choice} {b : H → Run} {w : Path} {m : Paired.Mask} {d : Fin 4}
    {Z : H → Finset X} {P : Finset (H → X)} {p : X → Path}

variable {u : ℕ} {key : X → Fin u} {S V L : H → Finset X}
    {g : H → Status} {M A N : H → ℚ}



open Assignment
variable {D E G : Type} [Fintype D] [Fintype E] [Fintype G]
theorem untouched (y : Named D E G r b) (j : H) (outside : j ∉ eligibleLate b) :
    j ∉ firstOwners r b y ∧ j ∉ univ.image (Assignment.front r b y).2 ∧
    j ∉ univ.image (back r b y) := by
  refine ⟨?_,?_,?_⟩
  · intro h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact outside (commonSub r b (y.1 (.inl i)).property)
  · intro h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact outside (commonSub r b (y.1 (.inr i)).property)
  intro h
  obtain ⟨i,_,rfl⟩ := mem_image.mp h
  exact outside (acceptsLate r b y i)

theorem centerBox (y : Named D E G r b) (j : H) (outside : j ∉ eligibleLate b)
    (root : Option H) (score : H → ℕ) (i : E → Wide.Ticket) (t : G → Wide.Ticket) :
    Wide.pairBox p (poolAt p w d Z root (firstOwners r b y) score) w
      (Assignment.both r b y i t) j = Z j := by
  obtain ⟨a,u,v⟩ := untouched y j outside
  have base : poolAt p w d Z root (firstOwners r b y) score j = Z j := if_neg a
  ext x
  rw [Wide.pairBox,mem_filter,base]
  simp [Assignment.both,remote _ _ _ u,remote _ _ _ v]
end Seam.Pool
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
