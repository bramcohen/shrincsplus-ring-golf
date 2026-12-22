import Uniform2754IncompleteQuoteAverage
import Uniform2754IncompletePrefixTraceBudget
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {q t L : ℕ} {k : Fin 3} {j : Fin 44}

open LateCount.Full.Alive LateCount.Full.Alive.Prefix
namespace Stem.Layout

def dateTariff (k : Fin 3) (j : Fin 44) (d : ℕ) : DateTariff q :=
  fun x y r => decodedCost k j x y d r

theorem dateTariffNN (k : Fin 3) (j : Fin 44) (d : ℕ) (x : Ticket) (y : Bucket q)
    (r : Fin q → ℕ) : 0 ≤ dateTariff k j d x y r := by
  unfold dateTariff decodedCost orderedCost subsetCost
  apply mul_nonneg (by positivity)
  apply sum_nonneg
  intro a _
  apply prod_nonneg
  intro i _
  unfold decodedRate
  split_ifs <;> positivity

def traceAmount (k : Fin 3) (j : Fin 44) (q d : ℕ) :=
  traceTotal (univ : Finset (Trace q j.val)) (selectedQuote k (dateTariff k j d))

theorem quoteBudget {M : ℕ → ℚ≥0}
    (bound : ∀ d ≤ q, traceAmount k j q d * rateScale k j ^ d ≤ (M d : ℚ)) :
    TraceBudget j k q M := by
  intro d hd
  refine ⟨Trace q j.val,univ,(fun x y tr => LateCount.Full.Alive.Prefix.observed k x y tr (j.val+1)),
    selectedPay k (dateTariff k j d),traceAmount k j q d,
    (fun x y tr _ => payNN (dateTariffNN _ _ _) x y tr),?_,
    (selectedAverage (k:=k) (j:=j.val) (dateTariff (q:=q) k j d)).le,bound d hd⟩
  intro x y p r e
  obtain ⟨tr,eq,pay⟩ := payCover (F:=dateTariff k j d) (fun _ _ _ => rfl) e
  exact ⟨tr,mem_univ _,eq,pay⟩

#print axioms quoteBudget
end Stem.Layout
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
