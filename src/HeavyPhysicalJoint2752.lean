import HeavyJointTail2752
import HeavyPhysical2752
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch
open _root_.Alias29.Digest (Ticket)
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.LateCount.Full
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000

open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
namespace JointPrice
open LargePort
variable {n : ℕ} {p : Fin 44}

def degrees (p : Fin 44) (n : ℕ) : Finset ℕ :=
  if 40 ≤ p.val then Icc 3 n else univ.image fun m : Fin 9 => m.val + 3

def price (p : Fin 44) (n d : ℕ) (z : Key) : ℚ :=
  if 40 ≤ p.val then price44 p n d z
  else if d < 11 then price40 p n d z else priceTail p n z

theorem on_cells (k : Fin 3) (hn : 0 < n) (lo : 36 ≤ p.val) :
    historyCost k p hn ≤
      ∑ d ∈ degrees p n, ∑ z ∈ cells n, mass k hn p.isLt z * price p n d z := by
  by_cases stop : 40 ≤ p.val
  · simp only [historyCost,degrees,price,if_pos stop]
    refine (history44 k hn stop).trans_eq ?_
    simp only [mul_sum]
    rw [sum_comm]
  · simp only [historyCost,degrees,price,if_neg stop]
    rw [sum_image (by
      intro a _ b _ eq
      change a.val+3 = b.val+3 at eq
      exact Fin.ext (by omega))]
    refine sum_le_sum fun m _ => ?_
    by_cases h : m.val < 8
    · simp only [if_pos h,if_pos (by omega : m.val+3 < 11)]
      exact history40 k hn lo (by omega) m
    · simp only [if_neg h,if_neg (by omega : ¬m.val+3 < 11)]
      exact history_tail k hn lo

abbrev Cell (n : ℕ) := ↥(cells n)

theorem physical_joint (k : Fin 3) (hn : 0 < n) (lo : 36 ≤ p.val) :
    W k n * prob n (deepAt p.val k n) ≤
      W k n * ∑ d ∈ degrees p n, ∑ z : Cell n, mass k hn p.isLt z.val * price p n d z.val := by
  refine (history_bound k p hn lo).trans (mul_le_mul_of_nonneg_left ?_ (W_nonneg k n))
  refine (on_cells k hn lo).trans_eq (sum_congr rfl fun d _ => ?_)
  exact (sum_attach (cells n) (fun z => mass k hn p.isLt z * price p n d z)).symm

#print axioms on_cells
#print axioms physical_joint
end JointPrice
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
