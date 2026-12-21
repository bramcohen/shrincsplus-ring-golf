import Uniform2754LatePrefixQuote
import Uniform2754IncompleteD1QuietReward

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

set_option Elab.async false

theorem belowLimit (b z m : ℕ) : below b z m ≤ wordCount b := by
  unfold below
  split
  · exact le_rfl
  refine (List.length_filter_le _ _).trans ?_
  simp [choices]

theorem productLimit (b z d : ℕ) (ms : List ℕ) :
    (ms.map (fun m => below b z (m &&& d))).prod ≤ wordCount b ^ ms.length := by
  induction ms with
  | nil => simp
  | cons m ms ih =>
    rw [List.map_cons,List.prod_cons,List.length_cons,Nat.pow_succ,Nat.mul_comm]
    exact Nat.mul_le_mul ih (belowLimit _ _ _)

theorem choiceLimit (b d : ℕ) (ms zs : List ℕ) :
    (zs.map fun z => (ms.map fun m => below b z (m &&& d)).prod).sum ≤
      zs.length * wordCount b ^ ms.length := by
  induction zs with
  | nil => simp
  | cons z zs ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add ih (productLimit _ _ _ _)

theorem signedLimit (ds : List ℕ) (sgn cost : ℕ → ℕ) (N : ℕ)
    (bound : ∀ d, cost d ≤ N) :
    (ds.map fun d => (-1 : Int)^(sgn d) * cost d).sum ≤ (↑(ds.length * N) : Int) := by
  have sign (n : ℕ) : (-1 : Int)^n = 1 ∨ (-1 : Int)^n = -1 := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ]; rcases ih with h|h <;> simp [h]
  induction ds with
  | nil => simp
  | cons d ds ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Int.natCast_add,Int.add_comm]
    apply Int.add_le_add ih
    have le := bound d
    rcases sign (sgn d) with h|h
    · rw [h,one_mul]
      omega
    · rw [h,neg_one_mul]
      omega

theorem countLimit (b fail : ℕ) (ms : List ℕ) :
    (rankCount b fail ms).toNat ≤ 16 * wordCount b ^ (ms.length+1) := by
  let N := wordCount b ^ (ms.length+1)
  let cost := fun d => ((choices b).map fun z =>
    (ms.map fun m => below b z (m &&& (d ||| fail))).prod).sum
  have bound (d : ℕ) : cost d ≤ N := by
    have e : (choices b).length = wordCount b := by simp [choices]
    unfold N
    rw [Nat.pow_succ']
    simpa only [e] using choiceLimit b (d ||| fail) ms (choices b)
  let ds := (List.range 16).filter (fun d =>
    (d &&& ms.foldl (· ||| ·) 0) == d && (d &&& fail) == 0)
  have len : ds.length ≤ 16 := (List.length_filter_le _ _).trans (by simp)
  have le : rankCount b fail ms ≤ (↑(ds.length * N) : Int) :=
    signedLimit ds (fun d => ((List.range 4).filter (fun i => d.testBit i)).length) cost N bound
  have mult := Nat.mul_le_mul_right N len
  change _ ≤ 16 * N
  omega

#print axioms countLimit
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
