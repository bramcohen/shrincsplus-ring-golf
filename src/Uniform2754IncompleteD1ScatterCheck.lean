import Uniform2754IncompleteSideEligibility
import Uniform2754IncompleteD1ClassFold
import Uniform2754IncompleteD1LaneSum
import Uniform2754IncompleteD1JumpDigits
namespace Uniform2754.D1.Fresh
section
open Finset
open Uniform2754.SideEval.Wide (digit)
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 4096

open Uniform2754.SideEval.Wide (digitLand shiftDigit digitHigh digitVec vec vecBound)

def scatterMask (w n bits : ℕ) :=
  foldNat (fun j => if bits.testBit j then (2^w-1) * (2^w)^j else 0) n

theorem scatterMaskEq (w n bits : ℕ) :
    scatterMask w n bits = vec w n (fun j => if bits.testBit j then 2^w-1 else 0) := by
  rw [scatterMask,foldNatSum,vec,_root_.Alias29.Radix.encode]
  apply sum_congr rfl
  intro j _
  split <;> simp

theorem scatterMaskDigit (w n bits x j : ℕ) :
    digit w j (x &&& scatterMask w n bits) =
      if j < n ∧ bits.testBit j = true then digit w j x else 0 := by
  have room (i : ℕ) (_ : i < n) : (if bits.testBit i then 2^w-1 else 0) < 2^w := by
    have : 0 < (2:ℕ)^w := by positivity
    split <;> omega
  rw [digitLand,scatterMaskEq]
  by_cases h : j < n
  · rw [digitVec room h]
    cases e : bits.testBit j
    · simp
    simp only [if_true,h,and_self,Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_mod _ _
  rw [digitHigh (vecBound room) (by omega : n ≤ j)]
  simp [h]

def scatterShift (w n bits down up x : ℕ) :=
  ((x &&& scatterMask w n bits) >>> (down*w)) <<< (up*w)

theorem scatterShiftDigit (w n bits down up x d : ℕ) :
    digit w d (scatterShift w n bits down up x) =
      ∑ j ∈ range n, if bits.testBit j = true ∧ down ≤ j ∧ j-down+up = d
        then digit w j x else 0 := by
  rw [scatterShift,shiftDigit]
  by_cases h : up ≤ d
  · rw [if_pos h,Nat.shiftRight_eq_div_pow]
    have e (z : ℕ) : digit w (d-up) (z / 2^(down*w)) = digit w (down+(d-up)) z := by
      rw [digit,digit,Nat.div_div_eq_div_mul,←pow_add,Nat.add_mul]
    rw [e,scatterMaskDigit]
    have iff (j : ℕ) : (bits.testBit j = true ∧ down ≤ j ∧ j-down+up = d) ↔
        (j = down+(d-up) ∧ bits.testBit j = true) := by
      constructor
      · rintro ⟨bit,l,r⟩
        exact ⟨by omega,bit⟩
      · rintro ⟨eq,bit⟩
        exact ⟨bit,by omega,by omega⟩
    simp only [iff,ite_and,sum_ite_eq',mem_range]
  rw [if_neg h]
  symm
  apply sum_eq_zero
  intro j _
  rw [if_neg (by omega)]
end
section
open Finset
open Uniform2754.SideEval.Wide (digit)
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 4096

open Uniform2754.SideEval.Wide (weightedLaneSum Below)

structure Scatter where
  bits : ℕ
  down : ℕ
  up : ℕ
  weight : ℕ

namespace Scatter

def route (p : Scatter) (j d : ℕ) :=
  if p.bits.testBit j = true ∧ p.down ≤ j ∧ j-p.down+p.up = d then p.weight else 0

def transfer (w n : ℕ) (p : Scatter) (x : ℕ) :=
  scatterShift w n p.bits p.down p.up x

theorem transferDigit (w n : ℕ) (p : Scatter) (x d : ℕ) :
    p.weight * digit w d (transfer w n p x) =
      ∑ j ∈ range n, route p j d * digit w j x := by
  rw [transfer,scatterShiftDigit,mul_sum]
  apply sum_congr rfl
  intro j _
  rw [route]
  split <;> simp

def packed (w n k : ℕ) (p : ℕ → Scatter) (x : ℕ) :=
  foldNat (fun a => (p a).weight * transfer w n (p a) x) k

def matrix (k : ℕ) (p : ℕ → Scatter) (j d : ℕ) :=
  foldNat (fun a => route (p a) j d) k

theorem scatterDot (w n k : ℕ) (p : ℕ → Scatter) (x d : ℕ) :
    (∑ a ∈ range k, (p a).weight * digit w d (transfer w n (p a) x)) =
      ∑ j ∈ range n, matrix k p j d * digit w j x := by
  simp only [transferDigit,matrix,foldNatSum,sum_mul]
  exact sum_comm

theorem packedDigit {w n k : ℕ} (p : ℕ → Scatter) (x : ℕ)
    (room : ∀ d, (∑ j ∈ range n, matrix k p j d * digit w j x) < 2^w) (d : ℕ) :
    digit w d (packed w n k p x) = ∑ j ∈ range n, matrix k p j d * digit w j x := by
  rw [packed,foldNatSum,weightedLaneSum]
  · exact scatterDot _ _ _ _ _ _
  intro i
  rw [scatterDot]
  exact room i

end Scatter
end
section
open Finset
open Uniform2754.SideEval.Wide (digit)
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 4096

open Uniform2754.SideEval.Wide (Below weightedLaneSum guard guardIff)
namespace Scatter

def weightSum (k : ℕ) (p : ℕ → Scatter) := foldNat (fun a => (p a).weight) k

theorem transferBelow {w x B : ℕ} (src : Below w B x) (pos : 0 < B)
    (n : ℕ) (p : Scatter) : Below w B (transfer w n p x) := by
  intro d
  rw [transfer,scatterShift,Uniform2754.SideEval.Wide.shiftDigit]
  split
  · rw [Nat.shiftRight_eq_div_pow]
    have eq (j z : ℕ) : digit w j (z / 2^(p.down*w)) = digit w (p.down+j) z := by
      rw [digit,digit,Nat.div_div_eq_div_mul,←pow_add,Nat.add_mul]
    rw [eq,scatterMaskDigit]
    split
    · exact src _
    exact pos
  exact pos

theorem packedRead {w n k x B : ℕ} (p : ℕ → Scatter)
    (src : Below w B x) (pos : 0 < B) (room : weightSum k p * B < 2^w) (d : ℕ) :
    digit w d (packed w n k p x) = ∑ j ∈ range n, matrix k p j d * digit w j x := by
  apply packedDigit
  intro i
  rw [←scatterDot]
  rw [weightSum,foldNatSum,sum_mul] at room
  refine lt_of_le_of_lt (sum_le_sum ?_) room
  intro a _
  exact Nat.mul_le_mul_left _ (Nat.le_of_lt (transferBelow src pos n (p a) i))

theorem guardedRead {w n k x b : ℕ} (p : ℕ → Scatter)
    (hw : 0 < w) (hb : b ≤ w) (ok : guard w n b x = true)
    (room : weightSum k p * 2^b < 2^w) (d : ℕ) :
    digit w d (packed w n k p x) = ∑ j ∈ range n, matrix k p j d * digit w j x := by
  exact packedRead p ((guardIff hw hb).mp ok).2 (by positivity) room d

end Scatter
end
section
open Finset
open Uniform2754.SideEval.Wide (digit)
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 4096

open Uniform2754.SideEval.Wide (weightedLaneSum)
open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.LoadFamily (jumpUnit)
namespace Scatter

def edge (b j : ℕ) (p : Scatter) :=
  if p.bits.testBit j = true ∧ p.down ≤ j then (2^b)^(j-p.down+p.up) else 0

theorem edgeDigit {b : ℕ} (hb : 0 < b) (p : Scatter) (j d : ℕ) :
    p.weight * digit b d (edge b j p) = route p j d := by
  rw [edge,route]
  split
  · rename_i h
    rw [jumpUnit b hb]
    simp [h.1,h.2,eq_comm]
  rename_i h
  rw [if_neg (fun ht => h ⟨ht.1,ht.2.1⟩)]
  simp

def column (b k : ℕ) (p : ℕ → Scatter) (j : ℕ) :=
  foldNat (fun a => (p a).weight * edge b j (p a)) k

theorem columnDigit {b k : ℕ} (hb : 0 < b) (p : ℕ → Scatter)
    (room : weightSum k p < 2^b) (j d : ℕ) :
    digit b d (column b k p j) = matrix k p j d := by
  rw [column,foldNatSum,weightedLaneSum]
  · simp only [matrix,foldNatSum,edgeDigit hb]
  intro i
  rw [weightSum,foldNatSum] at room
  refine lt_of_le_of_lt (sum_le_sum ?_) room
  intro a _
  rw [edgeDigit hb,route]
  split <;> simp

end Scatter
end
section
open Finset
open Uniform2754.SideEval.Wide (digit)
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 4096

open Uniform2754.SideEval.Wide (digitAdd guard)
open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.LoadFamily (jumpUnit)
namespace Scatter

def routeCode (b : ℕ) : List ℕ → ℕ
  | [] => 0
  | d :: ds => (2^b)^d + routeCode b ds

theorem routeDigit {b : ℕ} (hb : 0 < b) (ds : List ℕ) (small : ds.length < 2^b) (i : ℕ) :
    digit b i (routeCode b ds) = ds.count i := by
  induction ds generalizing i with
  | nil => simp [routeCode]
  | cons d ds ih =>
    rw [List.length_cons] at small
    have h (j) := ih (by omega) j
    rw [routeCode,digitAdd]
    · rw [jumpUnit b hb,h,List.count_cons]
      by_cases eq : i = d
      · simp [eq,add_comm]
      simp [eq,Ne.symm eq]
    intro j
    rw [jumpUnit b hb,h]
    have bound := List.count_le_length (a:=j) (l:=ds)
    split <;> omega

def check (b k : ℕ) (p : ℕ → Scatter) (routes : ℕ → List ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => check b k p routes n && decide ((routes n).length < 2^b) &&
    Nat.beq (column b k p n) (routeCode b (routes n))

theorem checkedMatrix {b k n : ℕ} {p : ℕ → Scatter} {routes : ℕ → List ℕ}
    (hb : 0 < b) (room : weightSum k p < 2^b) (ok : check b k p routes n = true)
    {j : ℕ} (hj : j < n) (d : ℕ) : matrix k p j d = (routes j).count d := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [check,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,Nat.beq_eq] at ok
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl|lt
    · rw [←columnDigit hb p room,ok.2,routeDigit hb _ ok.1.2]
    exact ih ok.1.1 lt

theorem checkedRead {b k n w x t : ℕ} {p : ℕ → Scatter} {routes : ℕ → List ℕ}
    (hb : 0 < b) (room : weightSum k p < 2^b) (ok : check b k p routes n = true)
    (hw : 0 < w) (ht : t ≤ w) (src : guard w n t x = true)
    (cap : weightSum k p * 2^t < 2^w) (d : ℕ) :
    digit w d (packed w n k p x) = ∑ j ∈ range n, (routes j).count d * digit w j x := by
  rw [guardedRead p hw ht src cap]
  apply sum_congr rfl
  intro j hj
  rw [checkedMatrix hb room ok (mem_range.mp hj)]

end Scatter
end
end Uniform2754.D1.Fresh
