import Uniform2754ChainRimPostLagLoad
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical
open Finset Contacts Batch
open Seam.PhysicalSum.Bands.Cohorts.ChainRim
open scoped Classical
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 22000
section
/-- A union price for each physical cell. Ordered witnesses may overlap. -/
def Valid (X : Quote) := ∀ (j : Fin 44), inRange j → ∀ k (i : Fin 28), 4 ≤ i.val+1 →
    occurrenceCost (deepAt j.val) k (i.val+1) ≤ X j k i

theorem tiny {j : Fin 44} (inside : inRange j) (k : Fin 3) (i : Fin 28)
    (lo : 3 ≤ i.val+1) (hi : ¬4 ≤ i.val+1) :
    occurrenceCost (deepAt j.val) k (i.val+1) ≤ 0 := by
  rw [deepSplit]
  have shapeTiny : occurrenceCost (shape j.val 3) k (i.val+1) ≤ ordered j k i := by
    rw [ordered,dif_pos lo,if_pos inside]
    exact fixedThree _ _ _
  rw [Age.inactive (by intro a; exact hi a.2.2)] at shapeTiny
  exact add_nonpos shapeTiny (interiorTiny (inside.2.trans (by decide)) (by omega) k)

theorem charge {X : Quote} (pay : Valid X) :
    tableCost otherLayers ≤ (∑ j, tableCost (served X j)) + outsideEdge := by
  rw [remainingSum,outsideEdge,←sum_add_distrib]
  apply sum_le_sum
  intro j _
  rw [←tablePlus]
  apply tableMono
  intro k i
  by_cases inside : inRange j
  · have no : ¬edge j := by unfold inRange at inside;unfold edge;omega
    have nc : ¬Ordinary2754.covers j := by unfold inRange at inside;unfold Ordinary2754.covers;omega
    simp only [served,edgeRow,remaining,inside,no,nc,false_and,if_false,true_and,add_zero]
    by_cases large : 4 ≤ i.val+1
    · rw [if_pos large,if_neg (show ¬i.val+1 ≤ 2 by omega)]
      exact pay j inside k i large
    rw [if_neg large]
    split
    · exact le_rfl
    exact tiny inside k i (by omega) large
  have edgeIff : edge j ↔ ¬Ordinary2754.covers j := by
    unfold edge Ordinary2754.covers; unfold inRange at inside; omega
  by_cases small : i.val+1 ≤ 2
  · simp [remaining,served,edgeRow,small,inside,show ¬3 ≤ i.val+1 by omega]
  simp [served,edgeRow,remaining,inside,small,edgeIff,show 3 ≤ i.val+1 by omega]

theorem invoice {X : Quote} (pay : Valid X) {C L : ℚ}
    (budget : (∑ i,cost X i) ≤ C) (late : Edge.late * 10^6 ≤ L) :
    (∑ j∈outsideFour,outsideDelta j) ≤ C + L + 9199/1000 - 223761/100 := by
  rw [←arrange] at budget
  linarith only [outsideSigned,charge pay,budget,late,Edge.edgeBound]

theorem pooled {X : Quote} (pay : Valid X) {C L R H : ℚ}
    (budget : (∑ i,cost X i) ≤ C) (late : Edge.late * 10^6 ≤ L)
    (retain : (∑ i : Fin 26, retainedAt i) ≤ R)
    (room : H + R + C + L + 9199/1000 ≤ 62378397285/10^7) :
    H + (∑ i : Fin 26, retainedAt i) + (∑ j ∈ outsideFour, outsideDelta j) ≤ 40002297285/10^7 := by
  linarith only [invoice pay budget late,retain,room]

#print axioms pooled
end

/-- No per-row cutoffs are needed. A group may pay a single shared omission bound. -/
theorem lowBill {X : Quote} (pay : Valid X) {C L R lo : ℚ}
    (budget : (∑ i,cost X i) ≤ C) (late : Edge.late * 10^6 ≤ L)
    (retain : (∑ i : Fin 26, retainedAt i) ≤ R)
    (balance : R + C + L + 9199/1000 ≤ lo) :
    smallBill deepRate ≤ lo / 10^6 := by
  rw [actual_split,retained_exact,le_div_iff₀ (by norm_num : (0:ℚ) < 10^6),
    add_mul, div_mul_cancel₀ _ (by norm_num), outsideSigned]
  linarith only [retain,invoice pay budget late,balance]

/-- Six variable lines from the current low-load invoice. The retained allowance
and the layer-zero charge are inserted here once. -/
structure Prices (X : Quote) where
  three : ℚ
  complete : ℚ
  gap : ℚ
  late : ℚ
  warm : ℚ
  terminal : ℚ

namespace Prices
variable {X : Quote} (p : Prices X)
def total := p.three + p.complete + p.gap + p.late + p.warm + p.terminal +
    123/1000 + 9199/1000

theorem low (pay : Valid X)
    (interior : (∑ i,cost X i) ≤ p.three + p.complete + p.gap)
    (latePrice : Edge.late * 10^6 ≤ p.late)
    (retainedPriceBound : (∑ i : Fin 26, retainedAt i) ≤ p.warm + p.terminal + 123/1000) :
    smallBill deepRate ≤ p.total / 10^6 := by
  apply lowBill pay interior latePrice retainedPriceBound
  unfold total
  exact le_of_eq (by ring)

def targets (X : Quote) : Prices X :=
  ⟨1870230649/10^6,376549258/10^6,482,824391792/10^6,920097/1000,117578906/10^6⟩

theorem live (pay : Valid X)
    (interior : (∑ i,cost X i) ≤ (targets X).three + (targets X).complete + (targets X).gap)
    (latePrice : Edge.late * 10^6 ≤ (targets X).late)
    (retainedPriceBound : (∑ i : Fin 26, retainedAt i) ≤
      (targets X).warm + (targets X).terminal + 123/1000) :
    smallBill deepRate ≤ (4600170/1000) / 10^6 := by
  refine (low (targets X) pay interior latePrice retainedPriceBound).trans ?_
  unfold total targets
  norm_num

theorem room :
    (1011982/1000:ℚ) ≤ 273258277/10^5 ∧
    (4600170/1000:ℚ) + 1011982/1000 + 6256877285/10^7 = 62378397285/10^7 := by
  decide +kernel
end Prices

#print axioms Prices.live
#print axioms Prices.room
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical
