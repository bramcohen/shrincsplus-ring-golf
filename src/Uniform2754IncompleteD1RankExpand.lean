import Mathlib.Tactic.Eval
import Uniform2754IncompleteD1RankRuns
import Uniform2754IncompleteD1RankCost
namespace Uniform2754.SideEval.Wide.RankColumn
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

#print axioms runCostEq

def decZ6 (s : String) : ℕ :=
  (s.toList.foldl (fun (p : ℕ × ℕ) ch =>
    let v := ch.toNat
    let d := if v < 44 then v - 35 else if v < 92 then v - 36 else v - 37
    if d < 64 then (p.1 + (d <<< p.2), p.2 + 6)
    else (p.1, p.2 + 6 * (d - 62))) (0, 0)).1

end Uniform2754.SideEval.Wide.RankColumn
