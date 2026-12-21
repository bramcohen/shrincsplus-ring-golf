import Uniform2754CarrierFifthLabels
import Uniform2754CarrierWordShape
import Uniform2754CarrierRestore

/-! Clear the last shift price at H! times the common dyadic scale.
Each bundle fixes a mask and opened count. Its rank weights include
the unused slot factors, with the center count still free. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.Fifth
open Finset _root_.Uniform2754.CarrierRawMenu
noncomputable section
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 1024

structure Bundle where
  a : ℕ
  weights : ℕ → ℕ
  fs : List Slot

namespace Bundle

def words (r : Bundle) := _root_.Uniform2754.CarrierRawMenu.paths r.fs r.a

def block (r : Bundle) (i k : ℕ) (ws : List ℕ) : Block :=
  ⟨k,r.a-k,i,(indices ws).1,(indices ws).2.1,(indices ws).2.2,
    r.weights k,(ws.map fee).prod⟩

def ranks (r : Bundle) (H : ℕ) :=
  _root_.Uniform2754.CarrierDerivative.total
    (fun k => r.weights k * (H.factorial / k.factorial)) (r.a+1)

def directFee (r : Bundle) (H i t d : ℕ) (ws : List ℕ) :=
  let j := (indices ws).1
  let l := (indices ws).2.2
  let u := t-l
  if l ≤ t ∧ u ≤ r.a-i ∧ r.a-i-u+(j-l)=d then
    (ws.map fee).prod * (r.a-i).choose u * 512^(H-u)
  else 0

def charge (r : Bundle) (H i t d : ℕ) :=
  r.ranks H * (r.words.map (r.directFee H i t d)).sum

def physical (r : Bundle) (i t d : ℕ) :=
  ∑ k ∈ range (r.a+1),
    (r.words.map fun ws => shiftPrice false (r.block i k ws) i t d).sum

def unit (H : ℕ) : ℚ := (H.factorial : ℚ) * 512^H

theorem path_eq (r : Bundle) (H i t d k : ℕ) (ws : List ℕ) (ha : r.a ≤ H) (hk : k ≤ r.a) :
    shiftPrice false (r.block i k ws) i t d * unit H =
      ((r.weights k * (H.factorial / k.factorial) * r.directFee H i t d ws : ℕ) : ℚ) := by
  simp only [shiftPrice,block,increase,Block.departures,Block.opened,Nat.add_sub_of_le hk,
    true_and,directFee]
  split
  · rename_i cond
    let u := t-(indices ws).2.2
    have hu : u ≤ H := by unfold u; omega
    have den : (H.factorial : ℚ) =
        (k.factorial : ℚ) * (↑(H.factorial / k.factorial) : ℚ) := by
      exact_mod_cast (Nat.mul_div_cancel' (Nat.factorial_dvd_factorial (hk.trans ha))).symm
    have pow : (512:ℚ)^H = 512^u * 512^(H-u) := by
      rw [← pow_add,Nat.add_sub_of_le hu]
    simp only [localFee,release,Block.departures,Block.opened,Nat.add_sub_of_le hk,
      Bool.false_eq_true,if_false,unit,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    rw [den,pow]
    have pos : (k.factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
    rw [div_eq_mul_inv,one_div,inv_pow]
    have nz : (512:ℚ)^u ≠ 0 := by positivity
    conv_rhs => rw [← one_mul (r.weights k : ℚ),← inv_mul_cancel₀ pos,← one_mul (r.weights k : ℚ),← inv_mul_cancel₀ nz]
    unfold u
    ring
  · simp

theorem charge_eq (r : Bundle) (H i t d : ℕ) (ha : r.a ≤ H) :
    r.physical i t d * unit H = (r.charge H i t d : ℚ) := by
  rw [physical,charge,ranks,_root_.Uniform2754.CarrierDerivative.total_eq,sum_mul,sum_mul,Nat.cast_sum]
  refine sum_congr rfl fun k hk => ?_
  have bound := Nat.le_of_lt_succ (mem_range.mp hk)
  induction r.words with
  | nil => simp
  | cons w ws ih =>
    rw [List.map_cons,List.sum_cons,add_mul,ih,List.map_cons,List.sum_cons,mul_add,Nat.cast_add]
    rw [path_eq r H i t d k w ha bound]

#print axioms charge_eq
end Bundle
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.Fifth
