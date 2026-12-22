import Uniform2754OrderedStartFold
import Uniform2754OrderedStartBucket
import Uniform2754OrderedStartLoss
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open Finset
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 20000
set_option Elab.async false
set_option exponentiation.threshold 512

namespace Start.Pooled

open OrderedViews

/-- A finite sum representing the ordinary line. X denotes a prefix moment
and Y includes the rolled price and the outer weight. Every dropped prefix
is charged once in loss. -/
structure Receipt (ι : Type) where
  terms : Finset ι
  f : ι → ℕ
  X : ι → ℚ
  Y : ι → ℚ
  U : ι → ℕ
  V : ι → ℕ
  loss : ℚ
  decomposition : ordinary ≤ (∑ i ∈ terms, X i * Y i) + loss
  prefixCap : ∀ i ∈ terms, X i ≤ prefixUpper (f i) (U i)
  nonnegative : ∀ i ∈ terms, 0 ≤ Y i
  suffixCap : ∀ i ∈ terms, Y i ≤ suffixUpper (f i) (V i)
  grouped : ∀ j < 4096, gather terms U V j ≤ bucket j

variable {ι : Type}

theorem Receipt.normal (r : Receipt ι) :
    ordinary ≤ 300907781 / 2^20 + r.loss :=
  r.decomposition.trans (add_le_add
    (((gathered r.grouped).price r.prefixCap r.nonnegative r.suffixCap).trans limit) le_rfl)

theorem Receipt.paid (r : Receipt ι)
    (last : ∀ k, ∀ n ∈ loads, Terminal12 k n) (lost : r.loss ≤ omittedFee) :
    actual ≤ 300907903 / 2^20 := by
  refine (pooled last).trans ?_
  refine (add_le_add (r.normal.trans (add_le_add le_rfl (lost.trans omission_limit))) le_rfl).trans ?_
  norm_num

theorem Receipt.saving (r : Receipt ι)
    (last : ∀ k, ∀ n ∈ loads, Terminal12 k n) (lost : r.loss ≤ omittedFee) :
    actual + 76035747 / 2^20 ≤
      ∑ k, ∑ n ∈ loads, ∑ z ∈ _root_.Uniform2754.PriceBridge.Deep.Start.Ordered.cells k n,
        (_root_.Uniform2754.PriceBridge.Deep.Start.ticks k n z.1 z.2 : ℚ) / 2^20 := by
  rw [allocationEq]
  exact (add_le_add (r.paid last lost) le_rfl).trans (by norm_num)

/-- Audit interface for the pooled ordered line. X is the prefix charge.
Y is the suffix charge with the outer weight. -/
theorem pooledSaving {I : Finset ι} {u v f : ι → ℕ} {X Y : ι → ℚ} {loss : ℚ}
    (ordinaryDecomposition : ordinary ≤ (∑ i ∈ I, X i * Y i) + loss)
    (prefixBound : ∀ i ∈ I, X i ≤ prefixUpper (f i) (u i))
    (suffixNonnegative : ∀ i ∈ I, 0 ≤ Y i)
    (suffixBound : ∀ i ∈ I, Y i ≤ suffixUpper (f i) (v i))
    (bucketAgreement : ∀ j < 4096, gather I u v j ≤ bucket j)
    (terminal12 : ∀ k, ∀ n ∈ loads, Terminal12 k n)
    (lossBound : loss ≤ omittedFee) :
    actual + 76035747 / 2^20 ≤
      ∑ k, ∑ n ∈ loads, ∑ z ∈ _root_.Uniform2754.PriceBridge.Deep.Start.Ordered.cells k n,
        (_root_.Uniform2754.PriceBridge.Deep.Start.ticks k n z.1 z.2 : ℚ) / 2^20 :=
  Receipt.saving ⟨I,f,X,Y,u,v,loss,ordinaryDecomposition,prefixBound,suffixNonnegative,
    suffixBound,bucketAgreement⟩ terminal12 lossBound

#print axioms pooledSaving
#print axioms Receipt.paid
#print axioms Receipt.saving
end Start.Pooled
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
