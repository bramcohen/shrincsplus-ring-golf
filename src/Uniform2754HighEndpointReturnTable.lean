import Uniform2754HighEndpointReturnCount
import Uniform2754WorkerCoverPackAll
/-! (RD) against the review's table: with CH26's dpAgrees_table the cover count is the
published coefficient `coeff c (m - c)` (= markCoeff, MarkerExact.json) for m - c < 78. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
open Contacts Batch Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section

variable (k : Fin 3) {n i m : ℕ} (x : Ticket)

theorem returnBoundTable (Q : ℚ) (nonneg : 0 ≤ Q) (A : Bucket n → Prop) (rate : Fin n → ℚ)
    (pos : ∀ a, 0 ≤ rate a) (hm2 : 2 ≤ m) (hm : m < 79)
    (eachR : ∀ b xs, A b → realization k x i 11 b xs → xs.length = m →
      probability (fun b => A b ∧ shape k (Event.path k x) i xs b) ≤
        Q * (∏ a ∈ owners xs, rate a) * ∏ τ ∈ retTiles xs, LateCount.Full.aliasWeight τ.2) :
    probability (bySizeR k x i 11 m A) ≤
      ∑ c ∈ Icc 1 2, Q * orderedCost univ rate (m - c) *
        ((_root_.Uniform2754.EndCovers.coeff c (m - c) : ℚ) / 1024^c) := by
  refine (returnBound k x Q nonneg A rate pos (by omega) hm2 eachR).trans (le_of_eq ?_)
  apply sum_congr rfl
  intro c hc
  have hc2 := (mem_Icc.mp hc).2
  have hc1 := (mem_Icc.mp hc).1
  rw [_root_.Uniform2754.EndCoverDP.Pack.dpAgrees_table c (m - c) hc2 (by omega)]

#print axioms returnBoundTable
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
