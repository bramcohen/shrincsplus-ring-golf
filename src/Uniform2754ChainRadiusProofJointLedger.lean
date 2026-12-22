import Uniform2754ChainRadiusProofJointPrune
import Uniform2754ChainRadiusProofTenBudget
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 14000

open PhysicalSum.ChainRim.Duty
open PhysicalSum.ChainRim.Duty.LatePair

def prunedInvoice (i : Fin 3) (n : ℕ) (d : Fin 4) (incoming first : Bool)
    (w : Window) (E L : ℕ) (a : Address) :=
  Paired.Duty.billEnd (Event.width i) w.k (fun t => if t then L else E) d incoming first
    (tightQuote n (Event.width i) d (atAddress n w E L a) incoming (E+L))

def prunedMenus : Menus :=
  fun i n d incoming first w E L =>
    (insert 0 ((addresses n d w E L).image (prunedInvoice i n d incoming first w E L))).max'
      (insert_nonempty _ _)

theorem prunedSupport [Fact _root_.Uniform2754.WarmReplay] {i : Fin 3} {n : ℕ} {d : Fin 4} {w : Window}
    {g : Fin n → Status} {incoming first : Bool} (hi : n ≤ 28) (h : Paired.Duty.Tagged 7 g w) :
    Paired.Duty.Supports (Event.width i) 26 d (netComputed PhysicalSum.ChainRim.guide i n d)
      incoming first g w (prunedMenus i n d) := by
  intro p hp
  apply (tightPanel hi h hp).trans
  let E := Paired.load p false
  let L := Paired.load p true
  let freq := pickFrequency d g p
  have H : LatePair.Possible n d w E L freq := LatePair.possible h hp d
  let a : Address := (tierSize freq 2,tierSize freq 3,flags freq)
  have val : atAddress n w E L a = freq := actualDecode h hp d
  have mem : a ∈ addresses n d w E L := by
    refine mem_filter.mpr ⟨?_,by rw [val];exact H⟩
    exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le H.warm),mem_product.mpr
      ⟨mem_range.mpr (Nat.lt_succ_of_le H.cold),mem_univ _⟩⟩
  have eq : Paired.load p = (fun t => if t then L else E) := by funext t; cases t <;> rfl
  change _ ≤ prunedMenus i n d incoming first w E L
  change Paired.Duty.billEnd _ _ _ _ _ _ (tightQuote n _ d freq incoming (E+L)) ≤ _
  rw [eq,←val]
  exact le_max' _ _ (mem_insert_of_mem (mem_image_of_mem (prunedInvoice i n d incoming first w E L) mem))

theorem prunedDue [Fact _root_.Uniform2754.WarmReplay] : Due PhysicalSum.ChainRim.guide (deck (continuation prunedMenus) (onLast prunedMenus)) := by
  apply dutyMenus
  intro i n lo hi d
  constructor
  · intro incoming g w h
    exact prunedSupport hi h
  intro g h
  exact prunedSupport hi (Paired.Duty.Tagged.start ⟨Paired.Duty.fits h,h.ready,h.marks⟩)

#print axioms prunedDue

end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 14000
open PhysicalSum.ChainRim.PackedRow

def prunedDeck : LossDeck := deck (continuation prunedMenus) (onLast prunedMenus)

def prunedCharge (i : Fin 28) : ℚ :=
  ∑ j ∈ secondaryBands,
    (∑ k, Load.commonPrice k i * lossRate (restricted j prunedDeck) k i) * 10^6

theorem prunedCharges : dutyPrice prunedDeck = ∑ i,prunedCharge i := by
  unfold dutyPrice prunedCharge tableCost
  symm
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [←sum_mul,sum_comm]

theorem zeroPruned (i : Fin 28) (small : i.val+1 ≤ 2) : prunedCharge i = 0 := by
  simp [prunedCharge,lossRate,small]


theorem prunedAllocation {q : Fin 28 → ℚ}
    (cost : ∀ i : Fin 28, 3 ≤ i.val+1 → prunedCharge i ≤ q i)
    (budget : (∑ i ∈ univ.filter (fun i : Fin 28 => 3 ≤ i.val+1),q i) ≤ target) :
    dutyPrice prunedDeck ≤ target := by
  rw [prunedCharges,←sum_filter_add_sum_filter_not _ (fun i : Fin 28 => 3 ≤ i.val+1)]
  rw [sum_eq_zero (s:=univ.filter (fun i : Fin 28 => ¬ 3 ≤ i.val+1)) (fun i hi =>
    zeroPruned i (by have := (mem_filter.mp hi).2;omega)),add_zero]
  exact (sum_le_sum fun i hi => cost i (mem_filter.mp hi).2).trans budget

theorem prunedRetain [Fact _root_.Uniform2754.WarmReplay] {unit : ℕ} (hu : 0 < unit) :
    (∑ i : Fin 26,retainedAt i) ≤
      directPrice unit (fun _ q d => directWord q d) + (∑ i, prunedCharge i) + 123/1000 := by
  rw [←prunedCharges]
  exact exactPrice hu prunedDue

#print axioms prunedRetain
#print axioms prunedAllocation

end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
