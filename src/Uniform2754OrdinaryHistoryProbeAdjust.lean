import Uniform2754OrdinaryHistoryProbeNodes
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000


variable (k : Fin 3) (j : ℕ) (r : Ticket) (G : Ticket → ℚ) (T : Finset Probe) (q : Probe)
def corrected (n : ℕ) :=
  ∑ i,shareWeight i * weightedSweep k j r (reduced k j r G q (discountPoint i)) n T

theorem correction (n : ℕ) :
    adjusted k j r G T q n shareApprox = corrected k j r G T q n := by
  unfold corrected
  simp_rw [←powerAdjusted,adjusted]
  simp_rw [←avgTimes,←avgSeries]
  apply congrArg avg
  funext a
  rw [shareApprox,mul_sum]
  exact sum_congr rfl fun i _ => by ring

theorem shareCompare (h : ∀ a,0 ≤ G a) (n : ℕ) (hn : n < 28) :
    adjusted k j r G T q n reciprocalHits ≤ corrected k j r G T q n ∧
    corrected k j r G T q n ≤ 10001/10000 * adjusted k j r G T q n reciprocalHits := by
  rw [←correction]
  unfold adjusted
  rw [←avgTimes]
  have low (a : Bucket n) : 0 ≤ probeInvoice k j r G T a :=
    mul_nonneg (prod_nonneg (fun _ _ => h _)) (by unfold Masks.ind;split <;> norm_num)
  have u (a : Bucket n) : countHits k j r q a < 28 := by
    have f : (hits k j r q a).card ≤ n := (card_le_univ _).trans_eq (Fintype.card_fin n)
    exact f.trans_lt hn
  constructor
  · apply avgMono
    intro a
    exact mul_le_mul_of_nonneg_left (nodeBound ⟨_,u a⟩).1 (low a)
  apply avgMono
  intro a
  rw [mul_left_comm _ (probeInvoice ..)]
  exact mul_le_mul_of_nonneg_left (nodeBound ⟨_,u a⟩).2 (low a)

#print axioms shareCompare
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
