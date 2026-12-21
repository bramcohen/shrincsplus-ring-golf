import Uniform2754IncompleteSideBatchBound
import Uniform2754IncompleteSideBlock
namespace Uniform2754.SideEval.Wide.Batch
open Finset
set_option maxHeartbeats 2600000
variable {b : Batch} {k m a z : ℕ}

theorem dotEq (g : b.Grid) (t : 2 ≤ b.t) (hk : k < b.t)
    (ha : b.fits 0 a = true) (hz : b.fits 0 z = true) :
    pairedTotal b.w b.t b.n k a z =
      ∑ i ∈ range b.n, digit b.w (i*b.t+k) a * digit b.w ((b.n-1-i)*b.t+k) z := by
  have width := g.work
  have shift := g.shift
  have hw : 0 < b.w := by omega
  obtain ⟨la,sa⟩ := (guardIff hw (by omega : b.work ≤ b.w) (n := b.n*b.t)).mp ha
  obtain ⟨lz,sz⟩ := (guardIff hw (by omega : b.work ≤ b.w) (n := b.n*b.t)).mp hz
  have lim (i j : ℕ) : b.n*b.n*(digit b.w i a*digit b.w j z) < 2^(b.t*b.w) := by
    have n : b.n ≤ 2^11 := g.last
    have e : 11+11+(b.work+b.work) < b.t*b.w := by
      have := Nat.mul_le_mul_right b.w t
      omega
    refine lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul n n)
      (Nat.mul_le_mul (sa i).le (sz j).le)) ?_
    rw [←pow_add,←pow_add,←pow_add]
    exact Nat.pow_lt_pow_right (by decide) e
  have A (i) (_ : i < b.n*b.t) : digit b.w i a < 2^b.w := Nat.mod_lt _ (by positivity)
  have Z (i) (_ : i < b.n*b.t) : digit b.w i z < 2^b.w := Nat.mod_lt _ (by positivity)
  have eq := pairedTotalEq hw hk (show 0 < b.n by unfold n; omega) A Z
    (fun i _ j _ => lim (i*b.t+k) (j*b.t+k))
  rw [vecDigit,vecDigit,Nat.mod_eq_of_lt la,Nat.mod_eq_of_lt lz] at eq
  exact eq

theorem blockSum (m L h c p scale num : ℕ) :
    block m L h c p scale 0 num = ∑ i ∈ range num, pair m L h c p scale i := by
  induction num with
  | zero => simp [block]
  | succ n ih => rw [block,ih,sum_range_succ,zero_add]

def amount (b : Batch) (k m : ℕ) (left right : Frame) :=
  pairedTotal b.w b.t b.n k (b.value (b.L-1) m left) (b.value b.L m right)

theorem blockLe (g : b.Grid) (t : 2 ≤ b.t) (hk : k < b.t) (hm : b.age k ≤ max 1 m)
    (last : b.last = 2048-b.L) {left right : Frame}
    (l : b.checked (b.L-1) left) (r : b.checked b.L right)
    (hl : b.fits 0 (b.value (b.L-1) m left) = true)
    (hr : b.fits 0 (b.value b.L m right) = true) :
    block m b.L b.h (b.cap k) b.p b.scale 0 (2049-b.L) ≤ b.amount k m left right := by
  have nEq : 2049-b.L = b.n := by
    unfold n
    have := g.last
    have pos := g.size
    have le : b.L ≤ 2048 := le_trans
      (by simpa using Nat.mul_le_mul_left b.L (show 1 ≤ 2^b.h from Nat.pow_pos (by decide))) pos
    omega
  rw [amount,dotEq g t hk hl hr,blockSum,nEq]
  refine sum_le_sum fun i hi => ?_
  have h : i ≤ b.last := Nat.le_of_lt_succ (mem_range.mp hi)
  have eq : 2048-i-b.L = b.n-1-i := by unfold n; omega
  rw [pair,eq]
  exact Nat.mul_le_mul (sideLe g hk hm h l) (sideLe g hk hm (by unfold n; omega) r)

#print axioms blockLe
end Uniform2754.SideEval.Wide.Batch
