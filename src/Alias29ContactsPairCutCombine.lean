import Alias29ContactsPairCutRoot
import Alias29ContactsPairCutMean
import Alias29ContactsPairCutEnter
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Cut
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10200
variable {H : Type} [Fintype H] [DecidableEq H] {u b : ℕ}
   {U : Coin → Bill H} {Q : Quotes H}

theorem combineRoot (t : Table u b U Q) (hb : b≤11) :
    avg (fun x => normalized u false (owner u b x (U x))) ≤ normalized u false Q := by
  simp only [normalized,numerator,avgDivide,avgSeries,avgTimes]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro K _
  have q := replayTo u b U Q t hb b le_rfl false false (rootGroup K)
  rw [Nat.sub_self] at q
  exact mul_le_mul_of_nonneg_left (q (initial K)) (by positivity)

theorem assemble (k : Fin 3) (n b i : ℕ) (hi : i<44) (e : b=i/4)
    (P : Occurrence) (hp : ∀ a x, P k n a x → deepAt i k n a x)
    {T : Core k → Tail (Fin n)} {F : Core k → Fee (Fin n)}
    {Y : Core k → Bill (Fin n)} {U : Coin → Bill (Fin n)} {Q : Quotes (Fin n)}
    (h : Point k n b P T)
    (s : ∀ z, Residual b (T z) (F z))
    (o : ∀ z, Offer k z b (F z) (Y z))
    (projection : ∀ z : Core k, ∀ d j g,
      Restrict b g → Y z j g ≤ U (takeChanges (z.2,d)) j g)
    (t : Table (Event.width k) b U Q) :
    occurrenceCost P k n ≤ Load.unitCap k * normalized (Event.width k) false Q := by
  let u := Event.width k
  let f (x : Coin) := normalized u false (owner u b x (U x))
  have hb : b≤11 := by omega
  have v (d : Bool) : occurrenceCost P k n ≤
      Load.unitCap k * avg (fun z : Core k => f (takeChanges (z.2,d))) := by
    refine (ticketBound k n b i hi e P hp T F s h).trans ?_
    apply mul_le_mul_of_nonneg_left _ (Load.capPos _)
    apply avgMono
    intro z
    exact rootCost hb (o z) d _ (projection z d)
  have y := avgMono v
  rw [avgConst,avgTimes,globalCoins] at y
  exact y.trans (mul_le_mul_of_nonneg_left (combineRoot t hb) (Load.capPos _))

#print axioms assemble
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Cut
