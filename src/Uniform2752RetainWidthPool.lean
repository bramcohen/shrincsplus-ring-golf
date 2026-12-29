import Uniform2752RetainLateRates

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Retain2752
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open Tight.Bulk.Joint2752 (zRow)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000
set_option exponentiation.threshold 65536

def pairLanes (k : Fin 3) := lanes shelf (2^500) (Event.width k)
def pairEnd := finalLane HistU16B8N1.catalogue (2^500)

theorem common_lane (k : Fin 3) (b : Fin 11) (hb : b ≠ 1) :
    pairLanes k b = pairLanes 0 b := by
  funext m i n t j z
  simp only [pairLanes, lanes, shelf, if_neg hb]

theorem common_group (k : Fin 3) (q : ℕ) (d : Fin 4) :
    pairGrouped q d (pairLanes k) pairEnd = pairGrouped q d (pairLanes 0) pairEnd := by
  funext s
  simp only [pairGrouped, pairBill, common_lane k 7 (by decide)]

def pairTail (k : Fin 3) (q : ℕ) (d : Fin 4) :=
  commonPrefix k q (pairLanes k) (pairGrouped q d (pairLanes k) pairEnd)

theorem tail_shared (k : Fin 3) (q : ℕ) (d : Fin 4) (p : ℕ) (hp : p ≤ 4) (s : Marked) :
    pairTail k q d p s = pairTail 0 q d p s := by
  unfold pairTail
  rw [common_group k q d]
  induction p generalizing s with
  | zero => rfl
  | succ p ih =>
    let b : Fin 11 := ⟨7-(p+1),by omega⟩
    have late : ¬ b.val ≤ 2 := by unfold b; simp; omega
    have price : commonRate k b = commonRate 0 b := by simp only [commonRate, if_neg late]
    have book := common_lane k b (by omega)
    unfold b at price book
    rw [commonPrefix, commonPrefix]
    simp only [price, book, ih (by omega)]

def secondPay (q : ℕ) (d : Fin 4) (s : Marked) (n t c : ℕ) : ℚ :=
  if n < 26 then
    ∑ j ∈ range (s.base.lit+n+1),
      (pairLanes 0 2 ∅ s.base.lit n t j false * pairTail 0 q d 4 (s.step j n t c 0) +
       pairLanes 0 2 ∅ s.base.lit n t j true * pairTail 0 q d 4 (s.step j n t c 1))
  else 0

theorem second_expand (k : Fin 3) (q : ℕ) (d : Fin 4) (s : Marked) :
    pairTail k q d 5 s =
      dualScan s.base.two s.two fun t c =>
      dualScan s.base.three s.three fun y _ =>
        ∑ e ∈ range (q-s.base.size+1),
          freeFactor k 2 (q-s.base.size) e * secondPay q d s (t+y+e) t c := by
  have step : pairTail k q d 5 s =
      ChainRim.pairedStep s q 26 (current (Event.width k) 2) (pairLanes k 2 ∅ s.base.lit)
        (fun j n t c z => pairTail k q d 4 (s.step j n t c z)) := by
    unfold pairTail
    rw [show (5:ℕ) = 4+1 by rfl, commonPrefix] <;>
      rfl
  rw [step, common_lane k 2 (by decide)]
  simp only [ChainRim.pairedStep, Cohorts.planned, scan, freeFactor_eq, secondPay,
    tail_shared k q d 4 le_rfl]

theorem sum_width_scan (w : Fin 3 → ℚ) (n m : ℕ) (f : Fin 3 → ℕ → ℕ → ℚ) :
    (∑ k, w k * dualScan n m (f k)) =
      dualScan n m (fun i j => ∑ k, w k * f k i j) := by
  unfold dualScan scan
  simp only [mul_sum]
  rw [sum_comm (s := (univ : Finset (Fin 3)))]
  apply sum_congr rfl
  intro i _
  rw [sum_comm (s := (univ : Finset (Fin 3)))]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro k _
  ring

def pooledFree (w : Fin 3 → ℚ) (F e : ℕ) : ℚ :=
  (F.choose e : ℚ) * ∑ k, w k *
    ((Event.width k : ℚ) / ((Event.width k-1 : ℕ) : ℚ))^e

theorem pooledFree_eq (w : Fin 3 → ℚ) (F e : ℕ) :
    (∑ k, w k * freeFactor k 2 F e) = pooledFree w F e := by
  unfold pooledFree
  rw [mul_sum]
  apply sum_congr rfl
  intro k _
  rw [freeFactor_eq, Cohorts.unit, width_rate k 2 (Or.inr rfl)]
  ring

theorem pool_second (w : Fin 3 → ℚ) (q : ℕ) (d : Fin 4) (s : Marked) :
    (∑ k, w k * pairTail k q d 5 s) =
      dualScan s.base.two s.two fun t c =>
      dualScan s.base.three s.three fun y _ =>
        ∑ e ∈ range (q-s.base.size+1),
          pooledFree w (q-s.base.size) e * secondPay q d s (t+y+e) t c := by
  simp_rw [second_expand]
  rw [sum_width_scan]
  apply congrArg (dualScan _ _)
  funext t c
  rw [sum_width_scan]
  apply congrArg (dualScan _ _)
  funext y z
  simp only [mul_sum]
  rw [sum_comm (s := (univ : Finset (Fin 3)))]
  apply sum_congr rfl
  intro e _
  rw [← pooledFree_eq, sum_mul]
  exact sum_congr rfl fun k _ => (mul_assoc ..).symm

end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Retain2752
