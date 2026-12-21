import Uniform2754IncompleteD1MomentAudit

namespace Uniform2754.D1.Fresh
open Finset
open Uniform2754.SideEval.Wide (digit)
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 4096

def singleCap (data : ℕ) (z : ℕ × ℕ) :=
  if z.1 ≤ 28 ∧ z.2 = 1 then digit 272 z.1 data else 0

def singleCost (u q data c : ℕ) := upperCost u q c (digit 272 c data)

def singleSum (u q data : ℕ) (f : ℕ → ℕ) :=
  foldNat (fun i => singleCost u q data (i+1) * f (i+1)) q

def singleProfile (q w c : ℕ) :=
  (1+8*2^w) * (1+2*2^w)^(c-1) * (1+2^w)^(q-c)

theorem singleSumEq (u q data : ℕ) (hq : q ≤ 28) (f : ℕ × ℕ → ℕ) :
    (∑ z ∈ classPairs q, upperTable u q (singleCap data) z * f z) =
      singleSum u q data (fun c => f (c,1)) := by
  rw [singleFoldEq]
  · unfold singleFold singleSum
    rw [foldNatSum,foldNatSum]
    apply sum_congr rfl
    intro i hi
    have h : i+1 ≤ 28 := (mem_range.mp hi).trans_le hq
    simp only [upperTable,singleCap,h,and_self,if_true,singleCost]
  · intro c h ne
    simp [upperTable,singleCap,ne,upperCost]

theorem singleRoomEq (u q data : ℕ) (hq : q ≤ 28) :
    (∑ z ∈ classPairs q, upperTable u q (singleCap data) z) =
      singleSum u q data (fun _ => 1) := by
  simpa using singleSumEq u q data hq (fun _ => 1)

def singleAudit (u q data w r t a b x : ℕ) :=
  decide ((1 + singleSum u q data (fun _ => 1)) * 9^q < 2^w) &&
  auditDegrees w q (singleSum u q data (singleProfile q w)) (upperScale u q) r t a b x (q+1)

#print axioms singleSumEq
#print axioms singleRoomEq
end Uniform2754.D1.Fresh
