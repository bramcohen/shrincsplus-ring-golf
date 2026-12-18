import Uniform2754ChainPhysicalInvoice
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical
open Finset Contacts Batch
open Seam.PhysicalSum.Bands.Cohorts.ChainRim
open scoped Classical
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 22000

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
