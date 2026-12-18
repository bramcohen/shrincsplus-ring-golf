import Uniform2754OrdinaryHistoryMaskStep
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754
open Contacts Cover PhysicalRanks Finset Paired Paths Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 2350000
set_option maxRecDepth 18000
variable {H : Type} [Fintype H] [DecidableEq H] {q z : ℕ} {w : Path}

abbrev Strategy (H : Type) := Paired.Mask → Amount H
def maskedExit (u : ℕ) (d : Fin 4) (V : Strategy H) (x : Bits 4) : Cut.Bill H :=
  fun i g => max 0 (∑ m ∈ Partial.missing d,
    jointSum g u 7 (stencil (7:Fin 11).val x) (Partial.due i d m) defer
      (afterCost 7 m (V m) g) / (radix 7:ℚ)^Fintype.card H)

def maskedRaw (u : ℕ) (d : Fin 4) (V : Strategy H) :=
  Paired.normalized u false (earlyRows u 7 (maskedExit u d V))

variable (k : Fin 3) (n : ℕ) (d : Fin 4) (V : Strategy (Fin n))
theorem maskedOffer (b : Core k) (nn : ∀ m g r,0 ≤ V m g r)
    (next : ∀ m,Bridge (routeOf k) Prod.fst (routeOf k b) 7 defer
      (verifiedSuffix q z d (routeOf k b) m) (V m)) :
    Cut.Offer k b 7 (maskedFee q z d (routeOf k b))
      (maskedExit (Event.width k) d V ((takeChanges (b.2,false)).1 7)) where
  low := by
    intro i a
    unfold maskedFee
    apply sum_nonneg
    intro m _
    apply div_nonneg _ (Nat.cast_nonneg _)
    apply sum_nonneg
    intro y _
    rw [realWord]
    split
    · exact mul_nonneg (nonnegAvg _) (verifiedNN ..)
    exact le_rfl
  high _ _ := le_max_left _ _
  transfer := by
    intro i S M g hp old
    have hu := widthOK k
    have hw : ((routeOf k b).site 0).val < Event.width k := b.1.isLt
    have nz (j) := (Nat.cast_nonneg _).trans (Paired.totalHistory hu hw (old j))
    simp only [maskedFee,maskedExit,corrected]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_right ..) (prod_nonneg fun j _ => nz j))
    rw [sum_comm,mul_sum]
    apply sum_le_sum
    intro m hm
    exact maskStep hu hw 7 m (Partial.due i d m) defer safeDefer
      (verifiedNN q z d (routeOf k b) m) (nn m) (next m) S M g hp old

theorem maskedReplay (hq : n ≤ q) (v : Wave.valid q z) (nn : ∀ m g r,0 ≤ V m g r)
    (next : ∀ b : Core k,∀ m,Bridge (routeOf k) Prod.fst (routeOf k b) 7 defer
      (verifiedSuffix q z d (routeOf k b) m) (V m)) :
    occurrenceCost (deepAt (28+d.val)) k n ≤ Load.unitCap k *
      maskedRaw (Event.width k) d V := by
  refine Cut.assemble k n 7 (28+d.val) (by omega) (by omega) _ (fun _ _ e => e)
    (maskedPoint k d hq v) (fun b => maskedResidual q z d (routeOf k b))
    (fun b => maskedOffer k n d V b nn (next b)) ?_
    (table (Event.width k) 7 (maskedExit (Event.width k) d V))
  intro b bit i g _
  simp only [maskedExit,corrected,le_refl]

#print axioms maskedReplay
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754
