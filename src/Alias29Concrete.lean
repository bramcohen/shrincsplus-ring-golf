import Alias29PortSignerScan
import Alias29Miss
import Alias29Retry

namespace Alias29.SearchCost
open Finset BigOperators ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Shp
open Alias29.Shortage Alt131
set_option maxHeartbeats 1500000
set_option maxRecDepth 100000
noncomputable section
open scoped Classical

def fullScan := scan merkleNodeOf rsd

theorem scan_miss (i : ℕ) (hi : i < 7) (nt : i ≠ 3) :
    pr (failed fullScan (interval i) i) ≤ (1:ℝ)/2^(B (layer i)) :=
  failed_le fullScan i hi nt (interval_hit i hi)

/-- Worst allowed second phase cost off the lazy success event. -/
def topQ (i : ℕ) (o : Orc Node Ans (tr (index i))) : ℕ :=
  if Goodn merkleNodeOf rsd (tr (index i)) o then
    min (lzy merkleNodeOf rsd (tr (index i)) 1 o) (total i)
  else total i

def searchQ (i : ℕ) (A : Ans → Bool) (p : Space (tr i)) : ℕ :=
  if Goodn merkleNodeOf rsd (tr i) p.1 then
    min (lzyU merkleNodeOf rsd A (tr i) p) (total i)
  else total i

theorem search_fee {i : ℕ} (hi : i < 7) (nt : i ≠ 3) {A : Ans → Bool} (ha : Hit i A) :
    𝔼 p, z i ^ searchQ i A p ≤ (sr i : ℝ)/10^10 * z i ^ count i := by
  refine joint_cost hi nt ha _ ?_ ?_
  · intro p h; rw [searchQ,if_pos h]; exact min_le_left _ _
  · intro p; unfold searchQ; split
    · exact min_le_right _ _
    · exact le_rfl

theorem top_fee {i : ℕ} (hi : i < 8) (top : index i = 3) (extra : ℕ) :
    (𝔼 o, z i ^ (extra+topQ i o)) ≤ z i ^ (extra+count i) := by
  have h : (𝔼 o, z i ^ topQ i o) ≤ (sr i : ℝ)/10^10 * z i ^ count i := by
    refine top_cost hi top _ ?_ ?_
    · intro o g; rw [topQ,if_pos g]; exact min_le_left _ _
    · intro o;unfold topQ;split
      · exact min_le_right _ _
      · exact le_rfl
  rw [sr,if_pos top,Nat.cast_pow,Nat.cast_ofNat,div_self (by positivity),one_mul] at h
  simp only [pow_add,←mul_expect]
  exact mul_le_mul_of_nonneg_left h (pow_nonneg (zero_le_one.trans (z_band i).1) _)

theorem keygen :
    (𝔼 o, z 7 ^ (tree 3 - nodes 3 + 3 + topQ 7 o)) < (2:ℝ)^16 := by
  have h := top_fee (i:=7) (by decide) (by decide) (tree 3 - nodes 3 + 3)
  rw [show tree 3 - nodes 3 + 3 + count 7 = tree 3 + 12511 + 3 by decide +kernel] at h
  exact h.trans_lt Signing.keygen_le

theorem sign_top :
    (𝔼 o, z 3 ^ (tree 3 - nodes 3 + 1 + topQ 3 o)) ≤
      Signing.rate BUDGET_SIGN ^ (tree 3 + Signing.fee 3) * Signing.rate BUDGET_SIGN := by
  have h := top_fee (i:=3) (by decide) (by decide) (tree 3 - nodes 3 + 1)
  rw [show tree 3 - nodes 3 + 1 + count 3 = tree 3 + Signing.fee 3 + 1 by decide +kernel,
      pow_succ] at h
  exact h

#print axioms scan_miss
#print axioms search_fee
#print axioms keygen
#print axioms sign_top
end
end Alias29.SearchCost
