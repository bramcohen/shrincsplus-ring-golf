import Alias29ContactsPairExpectation
import Alias29ContactsPairPrice
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Contacts Finset Paths Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 10000

variable {H : Type} [Fintype H] [DecidableEq H]

def normalized (u : ℕ) (seen : Bool) (Q : Quotes H) :=
  numerator u seen Q / (u:ℚ)^Fintype.card H

theorem averageOwner (u : ℕ) (seen : Bool) (mark : Marks H) (T : Bool → Local H)
    (Q : Quotes H)
    (zero : ∀ i j g, average T i j g ≤ Q 11 i j g)
    (step : ∀ b, b<11 → ∀ i j g,
      avg (fun f => linear u b f mark (Q (b+1)) i j g) ≤ Q b i j g) :
    avg (fun x => normalized u seen (plan u mark T x)) ≤ normalized u seen Q := by
  simp only [normalized,numerator,avgDivide,avgSeries,avgTimes]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro K _
  exact mul_le_mul_of_nonneg_left
    (averaged u mark T Q zero step 11 (by decide) false seen (rootGroup K)) (by positivity)

theorem globalCoins (k : Fin 3) (f : Coin → ℚ) :
    avg (fun d => avg (fun z : Core k => f (takeChanges (z.2,d)))) = avg f := by
  have : Nonempty (Fin (Event.width k)) := ⟨⟨0,(Event.limits k).1⟩⟩
  rw [swapAvg,avgProd (A:=Fin (Event.width k)) (B:=Bits 44)]
  change avg (fun _ : Fin (Event.width k) => avg (fun x : Bits 44 => avg (fun d => f (takeChanges (x,d))))) = _
  rw [avgConst]
  rw [avgProd (A:=Changes) (B:=Bool)]
  exact meanChanges (fun c d => f (c,d))

structure Proof (u : ℕ) (mark : Marks H) (T : Bool → Local H) (Q : Quotes H) : Prop where
  valid : Valid u mark T
  zero : ∀ i j g, average T i j g ≤ Q 11 i j g
  step : ∀ b, b<11 → ∀ i j g,
      avg (fun f => linear u b f mark (Q (b+1)) i j g) ≤ Q b i j g

theorem combine (k : Fin 3) (n : ℕ) (seen : Bool) {mark : Marks (Fin n)}
    {T : Bool → Local (Fin n)} {Q : Quotes (Fin n)}
    (p : Proof (Event.width k) mark T Q) :
    occurrenceCost shallow k n + (if seen then occurrenceCost directHit k n else 0) ≤
      Load.unitCap k * normalized (Event.width k) seen Q := by
  let u := Event.width k
  let f (x : Coin) := normalized u seen (plan u mark T x)
  have h (d : Bool) : occurrenceCost shallow k n + (if seen then occurrenceCost directHit k n else 0) ≤
      Load.unitCap k * avg (fun z : Core k => f (takeChanges (z.2,d))) := by
    have q := occurrenceBound k n seen (Q:=fun z => plan u mark T (takeChanges (z.2,d)))
      (fun z => planBound mark T k z d p.valid)
    simpa only [f,normalized,Fintype.card_fin] using q
  have z := avgMono h
  rw [avgConst,avgTimes,globalCoins] at z
  exact z.trans (mul_le_mul_of_nonneg_left (averageOwner u seen mark T Q p.zero p.step) (Load.capPos _))

#print axioms combine
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired
