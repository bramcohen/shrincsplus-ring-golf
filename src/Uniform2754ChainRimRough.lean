import Uniform2754ChainRimInvoice
import Uniform2754ChainRimBroad
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim.PackedRow
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open Pool Pool.BatchData Assignment Bands Bands.Cohorts
open Wide.History2754.Draws Signed
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000


open Polynomial



theorem fiveBroad (s R n c D j N a h y l : ℕ) (hn : N ≤ n)
    (ha : a ≤ N) (hh : h ≤ a) (hy : y ≤ N-a) (hl : l ≤ y) (hot : h+l ≤ 3) :
    kernelCost s R n (n-N+a) c (five N a h y l) D j ≤ broadCost s R n c N D j := by
  obtain ⟨A,sa,ea⟩ := exists_subset_card_eq (show a ≤ (univ : Finset (Fin N)).card by simpa)
  obtain ⟨F,fa,ef⟩ := exists_subset_card_eq (show h ≤ A.card by omega)
  obtain ⟨Y,ya,ey⟩ := exists_subset_card_eq (show y ≤ (univ \ A).card by
    rw [card_sdiff_of_subset sa,card_univ,Fintype.card_fin,ea]
    exact hy)
  obtain ⟨L,ly,el⟩ := exists_subset_card_eq (show l ≤ Y.card by omega)
  let z (i : Fin N) := if i ∈ A then 1 else 0
  have part := fivePartition (Z:=z) fa ya ly (fun _ => rfl)
  rw [Fintype.card_fin,ea,ef,ey,el] at part
  refine broad s R n (n-N+a) c D j N _ _ (F ∪ L) _ _ part (subset_univ _) ?_
    (by simp) ?_ ?_ ?_ ?_
  · exact (card_union_le F L).trans (by omega)
  · intro i _
    unfold z
    split <;> decide
  · have e : ∑ i,z i = a := by
      simp [z,ea]
    rw [card_univ,Fintype.card_fin,e]
    omega
  · intro i _
    unfold priceOf
    split_ifs <;> norm_num
  intro i _
  simp only [priceOf,mem_union]
  split_ifs <;> norm_num

open Bands.Cohorts.ChainRim (Sound)

theorem endBroad {x : Marked} {q p t c v z n u i j : ℕ}
    (h : Sound x q) (hr : Bands.Cohorts.ChainRim.Reach x q p t c) (hv : v ≤ x.base.lit+p)
    (late : Bands.Cohorts.ChainRim.Reach (x.step v p t c z) q n u i) (hj : j ≤ v+n)
    (d : Fin 4) (s D y : ℕ) :
    let b := terminal q d x (x.step v p t c z) p n j u i
    kernelCost s b.ctx.extra b.ctx.dark b.ctx.recent b.ctx.active b.ctx.blocks D y ≤
      broadCost s (x.base.lit+p-v) (q-j) j (q-(x.base.lit+p+n)) D y := by
  dsimp only [terminal,Marked.step,Counts.advance]
  simp only [Sound,Bands.Cohorts.ChainRim.Reach,Counts.size,Marked.step,Counts.advance] at h hr late
  apply fiveBroad <;> first | omega | unfold oldBound; split <;> omega

def rough (W : Library) (q : ℕ) (d : Fin 4) (count v n j : ℕ) (m w : Mask) :=
  let lim := if v+n ≤ 5 then v+n else min q (blockLimit (v+n))
  let N := q-(count+n)
  let R := count-v
  ∑ b ∈ ([.short,.early,.late] : List Region).toFinset,
    ∑ s ∈ range (R+1),∑ r ∈ range (q+1),
      ∑ a ∈ range (N+1),∑ h ∈ range (q+1),
        |((W.P q d count m b r)*(W.T q d lim w b s r)).coeff ((q+1)*a+h)| *
          broadCost s R (q-j) j N a h

theorem roughBound {x : Marked} {q p t c v z n u i j : ℕ}
    (h : Sound x q) (hr : Bands.Cohorts.ChainRim.Reach x q p t c) (hv : v ≤ x.base.lit+p)
    (late : Bands.Cohorts.ChainRim.Reach (x.step v p t c z) q n u i) (hj : j ≤ v+n)
    (d : Fin 4) (W : Library) (m w : Mask) :
    W.word q d x m v p t c z w j n u i ≤ rough W q d (x.base.lit+p) v n j m w := by
  let cell := terminal q d x (x.step v p t c z) p n j u i
  have hc : ∀ b ∈ cell.ctx.blocks,0 ≤ b.u := by
    intro b hb
    simp only [cell,terminal,five,List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl|rfl|rfl|rfl|rfl <;> norm_num
  unfold Library.word Library.cost together maskedCost rough
  dsimp only
  iterate 5
    apply sum_le_sum
    intro a ha
  refine mul_le_mul (le_abs_self _) (endBroad h hr hv late hj d _ _ _) ?_ (abs_nonneg _)
  exact kernelNN cell.ctx hc _ _ _

end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim.PackedRow
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000
open Polynomial _root_.Uniform2754.ChainRimPack












open _root_.Short2755.Primary.RootGame.Alias29.Geometry



open PhysicalSum.ChainRim.PackedRow

def peak (n : ℕ) (f : ℕ → ℚ) := max 0 ((range (n+1)).sup' (by simp) f)
theorem peakNN (n : ℕ) (f : ℕ → ℚ) : 0 ≤ peak n f := le_max_left ..
theorem peakUpper {n t : ℕ} (f : ℕ → ℚ) (h : t ≤ n) : f t ≤ peak n f :=
  le_trans (Finset.le_sup' f (show t ∈ range (n+1) by simpa)) (le_max_right ..)

def tailCost (W : Library) (q k : ℕ) (d : Fin 4) (D : EndCharges)
    (count v : ℕ) (m : Mask) :=
  ∑ w : Mask,banded (q-v) (min (q-v) 2) fun n =>
    if n<k then ∑ j ∈ range (v+n+1),peak n (fun t => D w v n t j) *
      max 0 (rough W q d count v n j m w)
    else 0

variable {u q k : ℕ} {d : Fin 4} {A : PairCharges} {D : EndCharges} {x : Marked}

theorem tailLimit (hu : Width u) (_h : Accounts u q A D) (hx : Sound x q)
    {p t c v z : ℕ} (r : Reach x q p t c) (hv : v ≤ x.base.lit+p)
    (hs : Sound (x.step v p t c z) q) (W : Library) (m : Mask) :
    close u k q D (x.step v p t c z) (W.word q d x m v p t c z) ≤
      tailCost W q k d D (x.base.lit+p) v m := by
  apply sum_le_sum
  intro w _
  refine le_trans ?_ (planCollapse hs (currentPos u 8) (smallCurrent hu 8)
    (F:=fun n => if n<k then ∑ j ∈ range (v+n+1),peak n (fun a => D w v n a j) *
      max 0 (rough W q d (x.base.lit+p) v n j m w) else 0) ?_)
  · apply planOrder (currentPos ..) hs
    intro n a i late
    split
    case isFalse => exact le_rfl
    apply sum_le_sum
    intro j hj
    have y : j ≤ v+n := Nat.lt_succ_iff.mp (mem_range.mp hj)
    exact mul_le_mul (peakUpper (fun b => D w v n b j) late.1)
      (max_le_max le_rfl (roughBound hx r hv late y d W m w)) (le_max_left ..) (peakNN ..)
  intro n
  split
  · exact sum_nonneg fun _ _ => mul_nonneg (peakNN ..) (le_max_left ..)
  exact le_rfl

def roughCost (W : Library) (q k : ℕ) (d : Fin 4) (A : PairCharges)
    (D : EndCharges) (l : ℕ) :=
  ∑ m ∈ Bands.first d,banded (q-l) (min (q-l) 2) fun p =>
    if p<k then ∑ v ∈ range (l+p+1),
      peak p (fun t => A 7 m l p t v false + A 7 m l p t v true) *
        max 0 (tailCost W q k d D (l+p) v m)
    else 0

theorem coarseEnd (hu : Width u) (h : Accounts u q A D) (hx : Sound x q) (W : Library) :
    pooled u k q d A D x (W.word q d) ≤ roughCost W q k d A D x.base.lit := by
  apply sum_le_sum
  intro m _
  refine le_trans ?_ (planCollapse hx (currentPos u 7) (smallCurrent hu 7)
    (F:=fun p => if p<k then ∑ v ∈ range (x.base.lit+p+1),
      peak p (fun t => A 7 m x.base.lit p t v false + A 7 m x.base.lit p t v true) *
        max 0 (tailCost W q k d D (x.base.lit+p) v m) else 0) ?_)
  · apply planOrder (currentPos ..) hx
    intro p t c r
    split
    case isFalse => exact le_rfl
    apply sum_le_sum
    intro v hv
    have e := Nat.lt_succ_iff.mp (mem_range.mp hv)
    have nz (z : Bool) := (le_max_left ..).trans (h.safe 7 (by decide) m _ _ _ r.1 r.fit.2.1 v e z)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (peakUpper (fun a => A 7 m x.base.lit p a v false + A 7 m x.base.lit p a v true) r.1)
        (le_max_left ..))
    rw [add_mul]
    refine add_le_add (mul_le_mul_of_nonneg_left ((tailLimit hu h hx r e
      (hx.advance r e (by decide) (fun _ => rfl)) W m).trans (le_max_right ..)) (nz false)) ?_
    by_cases y : v = x.base.lit+p
    · simp [y,h.stop]
    exact mul_le_mul_of_nonneg_left ((tailLimit hu h hx r e
      (hx.advance r e le_rfl (fun eq => (y eq).elim)) W m).trans (le_max_right ..)) (nz true)
  intro p
  split
  · exact sum_nonneg fun _ _ => mul_nonneg (peakNN ..) (le_max_left ..)
  exact le_rfl

