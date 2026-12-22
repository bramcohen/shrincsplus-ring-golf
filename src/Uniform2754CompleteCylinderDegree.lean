import Uniform2754CompleteMix
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}

namespace Coins.Account.CarrierEncode
open Rolling

def indicatorRates (p : Fin n → Bool) (i : Fin n) : ℚ × ℚ :=
  if p i then (0,1) else (1,0)

theorem expandIndicator (p : Fin n → Bool) (T : Rolling.Table) :
    expanded (indicatorRates p) T =
      degreeRate (∑ i, if p i then 1 else 0) T := by
  induction n generalizing T with
  | zero => simp [expanded,states,census,degreeRate]
  | succ n ih =>
    rw [expandOne,Fin.sum_univ_succ]
    let q := fun i : Fin n => p i.succ
    change (indicatorRates p 0).1 * expanded (indicatorRates q) T +
      (indicatorRates p 0).2 * expanded (indicatorRates q) (rise T) = _
    rw [ih,ih]
    cases h : p 0 <;> simp [indicatorRates,h,q,Nat.add_comm 1,degreeRate]

def activeSet (a : Lanes n) := univ.filter fun i => a i ≠ .none

theorem activeDegree (A : Finset (Fin n)) (T : Rolling.Table) :
    (∑ a ∈ states n with activeSet a = A, T (census a)) = degreeRate A.card T := by
  let p := fun i => decide (i ∈ A)
  have count : (∑ i, if p i then 1 else 0 : ℕ) = A.card := by
    simp [p,← sum_filter]
  rw [← count,← expandIndicator,expanded,sum_filter]
  refine sum_congr rfl fun a _ => ?_
  by_cases h : activeSet a = A
  · rw [if_pos h]
    have e : ∀ i ∈ (univ : Finset (Fin n)), weight (indicatorRates p i) (a i) = 1 := by
      intro i _
      by_cases k : a i = .none <;> simp [weight,indicatorRates,p,← h,activeSet,k]
    rw [prod_eq_one e,one_mul]
  rw [if_neg h]
  obtain ⟨i,ne⟩ : ∃ i, ¬ (i ∈ activeSet a ↔ i ∈ A) := by
    by_contra! e
    exact h (Finset.ext e)
  have zero : weight (indicatorRates p i) (a i) = 0 := by
    by_cases k : a i = .none <;> simp [activeSet,k] at ne <;>
      simp [weight,indicatorRates,p,k,ne]
  rw [prod_eq_zero (mem_univ i) zero,zero_mul]

#print axioms activeDegree
end Coins.Account.CarrierEncode
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
