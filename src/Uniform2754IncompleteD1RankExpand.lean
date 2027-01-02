import Uniform2754IncompleteD1RankRows
import Mathlib.Tactic.Eval
import Uniform2754IncompleteD1RankCost
namespace Uniform2754.SideEval.Wide.RankColumn
section
open Finset
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000
set_option Elab.async false

/-- A run is a 192-bit row with its multiplicity in the next byte. -/
def runLeaf (x : ℕ) : ℕ × ℕ :=
  let n := x / 2^192 % 256
  (n, x % 2^192 * ones 192 n)

def appendRuns (u v : ℕ × ℕ) : ℕ × ℕ :=
  (u.1+v.1, u.2 % 2^(u.1*192) + 2^(u.1*192) * v.2)

def score (f : ℕ → ℕ) (p : ℕ × ℕ) := ∑ i ∈ range p.1, f (digit 192 i p.2)

theorem scoreLeaf (f : ℕ → ℕ) (x : ℕ) :
    score f (runLeaf x) = x / 2^192 % 256 * f (x % 2^192) := by
  unfold score runLeaf
  dsimp only
  rw [sum_congr rfl (g := fun _ => f (x % 2^192)) (by
    intro i hi
    rw [digitSeed (by decide) (mem_range.mp hi) (Nat.mod_lt _ (by decide))])]
  simp

theorem scoreAppend (f : ℕ → ℕ) (u v : ℕ × ℕ) :
    score f (appendRuns u v) = score f u + score f v := by
  unfold score appendRuns
  dsimp only
  rw [sum_range_add]
  congr 1
  · apply sum_congr rfl
    intro i hi
    rw [mem_range] at hi
    have e : u.1*192 = i*192 + (u.1-i)*192 := by omega
    have dvd : 2^192 ∣ (2:ℕ)^((u.1-i)*192) :=
      Nat.pow_dvd_pow _ (by omega)
    have reduce (x : ℕ) : digit 192 i (x%2^(u.1*192)) = digit 192 i x := by
      rw [digit,e,pow_add,Nat.mod_mul_right_div_self,Nat.mod_mod_of_dvd _ dvd]
      rfl
    rw [←reduce (_ + _),Nat.add_mul_mod_self_left,Nat.mod_mod,reduce]
  · apply sum_congr rfl
    intro i _
    rw [digit,add_mul,pow_add,←Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ (by positivity),
      Nat.div_eq_of_lt (Nat.mod_lt _ (by positivity)),zero_add]
    rfl
end
section
open Finset
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000
set_option Elab.async false

def expand : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, _, x => runLeaf x
  | d+1, n, x =>
    let k := n/2
    if n ≤ 1 then runLeaf x else
      appendRuns (expand d k (x%2^(k*200))) (expand d (n-k) (x/2^(k*200)))

def weighted (f : ℕ → ℕ) (x : ℕ) := x / 2^192 * f (x % 2^192)

theorem weightedLeaf (f : ℕ → ℕ) (x : ℕ) :
    weighted f (x%2^200) = score f (runLeaf x) := by
  rw [weighted,scoreLeaf,show (2:ℕ)^200 = 2^192 * 256 by decide,
    Nat.mod_mul_right_div_self,Nat.mod_mod_of_dvd _ (dvd_mul_right _ _)]

theorem expandEq (f : ℕ → ℕ) (d n x : ℕ) :
    rowSum (weighted f) 200 d n x = score f (expand d n x) := by
  induction d generalizing n x with
  | zero => rw [rowSum,expand,weightedLeaf]
  | succ d ih =>
    rw [rowSum,expand]
    split
    · rw [weightedLeaf]
    · rw [ih,ih,scoreAppend]

def runCost (n x : ℕ) (ms : List ℕ) :=
  rowSum (weighted (fun y => maskFactor y ms)) 200 9 n x

theorem runCostEq {n x k y : ℕ} (ok : expand 9 n x = (k,y)) (lo : 0 < k)
    (hi : k ≤ 2048) (ms : List ℕ) :
    runCost n x ms = totalCost k y ms := by
  rw [runCost,expandEq,ok,totalCost,rowSumEq _ _ _ _ _ lo hi]
  rfl


def decZ6 (s : String) : ℕ :=
  (s.toList.foldl (fun (p : ℕ × ℕ) ch =>
    let v := ch.toNat
    let d := if v < 44 then v - 35 else if v < 92 then v - 37 else v - 38
    if d < 64 then (p.1 + (d <<< p.2), p.2 + 6)
    else (p.1, p.2 + 6 * (d - 62))) (0, 0)).1
end
end Uniform2754.SideEval.Wide.RankColumn
