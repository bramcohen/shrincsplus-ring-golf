import Uniform2754OutsideTripleEdgeAverage
import Uniform2754OutsideTripleEdgeResample
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Edge
open Contacts Batch Finset Uniform2754.HighSource Terminal
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 18000

private theorem convertCost (A : Occurrence) (k : Fin 3) (n : ℕ) :
    occurrenceCost A k n = Load.unitCap k *
      probability (fun u : Bucket n × Ticket => A k n u.1 u.2) := by
  rw [occurrenceCost,avgTimes,probability,avgProd]
  
theorem discount (k : Fin 3) (n i h N : ℕ) (endAt : i+1+N=46) :
    occurrenceCost (large i h) k n ≤ (n * Terminal.tariff N) * occurrenceCost (resampled i h N) k n := by
  rw [convertCost,convertCost,mul_left_comm (n * Terminal.tariff N)]
  apply mul_le_mul_of_nonneg_left _ (Load.capPos k)
  exact averaged (k:=k) endAt (fun u z => z.1.1.1.2) (fun u v p => ⟨v,p⟩)

theorem guardedSeven (k : Fin 3) (n i h : ℕ) (ht : h=10 ∨ h=11) (last : i+h≤44)
    (low : 32 ≤ i) (high : i≤34) {α : Type}
    (s : Ticket → Finset α) (F : Ticket → α → Fin n → Ticket → Prop)
    (v : ∀ x a, Incoming k n i x (F x a))
    (cover : ∀ x b, resampled i h (45-i) k n b x → ∃ a ∈ s x, history (F x a) b)
    (excess : ∀ x, ∀ a ∈ s x, ∑ b,max 0 (2048 * (v x a).fee b - 2) ≤ 24) :
    occurrenceCost (large i h) k n ≤ (n * (6814/13005/2048)) *
      (Load.unitCap k * avg (fun x =>
        (∑ a ∈ s x, probability (history (F x a)) * orderedCost univ (v x a).fee 7) *
          majorant n)) := by
  have g := discount k n i h (45-i) (by omega)
  let j : Fin 3 := ⟨34-i,by omega⟩
  rw [show 45-i=11+j.val by dsimp [j];omega,Terminal.rates] at g
  rw [show 11+j.val=45-i by dsimp [j];omega] at g
  refine g.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  simp_rw [sum_mul]
  apply casesCost k n _ s (fun x a b => resampled i h (45-i) k n b x ∧ history (F x a) b)
  · intro x b e
    obtain ⟨a,m,t⟩ := cover x b e
    exact ⟨a,m,e,t⟩
  exact fun x a m => localSeven (v x a) ht last (excess x a m)

#print axioms guardedSeven
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Edge
