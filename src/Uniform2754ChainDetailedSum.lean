import Uniform2754ChainDetailedRoot
namespace Uniform2754.ChainDetailed
open Finset Short2755.Primary.RootGame.Alias29
open Reentry ChainBins Paired.ChainHistory ChainCompact
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
variable {H : Type} [Fintype H] [DecidableEq H]

open Contacts

abbrev Prices := ℕ → ℕ → ℕ → ℕ

def scan (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => scan f n + f n

theorem scanEq (f : ℕ → ℕ) (n : ℕ) : scan f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [scan]
  | succ n ih => rw [scan,ih,sum_range_succ]

def binom (q k : ℕ) := q.factorial / (k.factorial * (q-k).factorial)
def subtotal (v : Prices) (u q : ℕ) :=
  scan (fun k => binom q k * ((u-1)^(q-k)*v u q k)) (q+1)

theorem decoded (v : Prices) (u q : ℕ) :
    (subtotal v u q:ℚ) / ((u:ℚ)^q * ChainGuard.U) =
    expectation q u (fun k => (v u q k:ℚ)/ChainGuard.U) := by
  rw [subtotal,scanEq,Nat.cast_sum,expectation,mul_comm ((u:ℚ)^q),←div_div]
  congr 1
  rw [sum_div]
  apply sum_congr rfl
  intro k hk
  have h : k ≤ q := Nat.lt_succ_iff.mp (mem_range.mp hk)
  rw [binom,← Nat.choose_eq_factorial_div_factorial h,Nat.cast_mul,Nat.cast_mul,
    Nat.cast_pow,mul_div_assoc,mul_div_assoc]

def chunk (v : Prices) (k : Fin 3) (i : ℕ) :=
  Load.pooled k.val (i+1) * (subtotal v (Event.width k) (i+1) * (Event.width k)^(28-(i+1)))
def raw (v : Prices) (k : Fin 3) := scan (chunk v k) 28

def weight (k : Fin 3) :=
  (Short2755.npos k:ℚ) * Load.unitCap k /
    (2^200 * ((Event.width k:ℚ)^28 * ChainGuard.U))

theorem rowEq (v : Prices) (k : Fin 3) (i : Fin 28) :
    Load.commonPrice k i * (Load.unitCap k * expectation (i.val+1) (Event.width k)
       (fun r => (v (Event.width k) (i.val+1) r:ℚ)/ChainGuard.U)) =
      weight k * (chunk v k i.val:ℚ) := by
  have h : (0:ℚ) < Event.width k := by fin_cases k <;> decide +kernel
  have hU : 0 < (ChainGuard.U:ℚ) := by unfold ChainGuard.U; positivity
  have e : (Event.width k:ℚ)^28 =
      (Event.width k:ℚ)^(i.val+1) * (Event.width k:ℚ)^(28-(i.val+1)) := by
    rw [← pow_add,Nat.add_sub_of_le (by omega)]
  rw [← decoded,Load.commonPrice,Load.common,weight,chunk,e,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow]
  field_simp <;> ring

def amount (v : Prices) := Ledger2754.charge (∑ k : Fin 3, weight k * raw v k)

theorem totalEq (v : Prices) :
    Ledger2754.charge (tableCost (fun k i => Load.unitCap k * expectation (i.val+1) (Event.width k)
       (fun r => (v (Event.width k) (i.val+1) r:ℚ)/ChainGuard.U))) = amount v := by
  unfold amount tableCost
  apply congrArg Ledger2754.charge
  apply sum_congr rfl
  intro k _
  simp_rw [rowEq]
  rw [←mul_sum,raw,scanEq,Nat.cast_sum,← Fin.sum_univ_eq_sum_range]
#print axioms totalEq
end
end Uniform2754.ChainDetailed
