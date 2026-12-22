import Uniform2754IncompleteD1RankRows
namespace Uniform2754.SideEval.Wide.RankColumn
open Finset
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000
set_option Elab.async false

def maskFactor (row : ℕ) (ms : List ℕ) : ℕ :=
  (ms.map fun m => digit 12 m row).prod

def totalCost (n x : ℕ) (ms : List ℕ) : ℕ :=
  rowSum (fun y => maskFactor y ms) 192 11 n x

theorem subdigit (i m x : ℕ) (hm : m < 16) :
    digit 12 m (digit 192 i x) = digit 12 (i*16+m) x := by
  have e : 192 = m*12 + (16-m)*12 := by omega
  have dvd : 2^12 ∣ (2:ℕ)^((16-m)*12) :=
    Nat.pow_dvd_pow _ (Nat.le_mul_of_pos_left _ (by omega))
  unfold digit
  rw [show (2:ℕ)^192 = 2^(m*12) * 2^((16-m)*12) by rw [←pow_add,←e],
    Nat.mod_mul_right_div_self,Nat.mod_mod_of_dvd _ dvd,Nat.div_div_eq_div_mul,
    ←pow_add,show i*192 + m*12 = (i*16+m)*12 by omega]

theorem totalCostEq {n : ℕ} (lo : 0 < n) (hi : n ≤ 2048)
    (x : ℕ) (ms : List ℕ) (small : ∀ m ∈ ms, m < 16) :
    totalCost n x ms = ((List.range n).map fun i =>
      (ms.map fun m => digit 12 (i*16+m) x).prod).sum := by
  rw [totalCost,rowSumEq _ _ _ _ _ lo hi,←List.sum_toFinset _ List.nodup_range]
  have eq : (List.range n).toFinset = range n := by ext; simp
  rw [eq]
  apply sum_congr rfl
  intro i _
  apply congrArg List.prod
  apply List.map_congr_left
  intro m hm
  exact subdigit _ _ _ (small m hm)

#print axioms totalCostEq
end Uniform2754.SideEval.Wide.RankColumn
