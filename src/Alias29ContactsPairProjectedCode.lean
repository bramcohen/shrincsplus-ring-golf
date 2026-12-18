import Alias29ContactsPairProjection
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Contacts Paths Finset _root_.Alias29.CDF _root_.Alias29.Radix _root_.Alias29.Alphabet
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 11100
set_option exponentiation.threshold 30000

def axisCode (n i v : ℕ) := 65536^(i*v) + 65536^(i*n)
def projectAll (b : ℕ) := _root_.Alias29.CDF.acc (fun j =>
  let a := _root_.Alias29.Alphabet.word (Paths.lookup b) j
  let n := cap b+1
  axisCode n 1 (digit a 0) * axisCode n 10 (digit a 1) *
    axisCode n 100 (digit a 2) * axisCode n 1000 (digit a 3)) (radix b)
theorem projectAllEq (b : ℕ) : projectAll b = massCode b := by
  rw [projectAll,_root_.Alias29.CDF.acc_eq,← Fin.sum_univ_eq_sum_range,massCode,pack,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro z _
  let f := fun (i : Fin 4) (x : Bool) =>
    (65536:ℕ)^(10^i.val * if x then vec b z i else cap b+1)
  have y : (∏ i,∑ x, f i x) = ∑ x : Masks.Mask, 1 * 65536^stamp (projVec (project b (z,x))) := by
    rw [Fintype.prod_sum (κ:=fun _ => Bool) f]
    apply sum_congr rfl
    intro x _
    unfold f
    rw [prod_pow_eq_pow_sum,one_mul]
    apply congrArg (fun i : ℕ => 65536^i)
    simp [Fin.sum_univ_succ,stamp,projVec,project,testRank,add_assoc]
  rw [←y]
  simp only [f,Fin.prod_univ_succ,Fin.prod_univ_zero,Fintype.sum_bool,if_true,
    Bool.false_eq_true,if_false,mul_one,axisCode,mul_assoc]
  simp only [vec,Paths.digitAt,digit,Nat.add_mod,Nat.mul_mod_right,zero_add,Nat.mod_mod]
  rfl

variable (u b k : ℕ) (n : Bool → ℕ) (m : Mask) (v : Bool) (d : Mask) (R : ℕ)
def projectionSum :=
  _root_.Alias29.Transform.cube 9 4 fun t =>
    (projectMass b t:ℤ) * (orientInt d (markSlot b t) * codeTerm u b k n m v t R)
theorem projectionSumEq : projectionSum u b k n m v d R = integralCode u b k n m v d R := by
  exact (projectSum b (fun t x => orientInt d x * codeTerm u b k n m v t R)).symm

def projChunk (b z w : ℕ) :=
  (projectAll b >>> (1600*(z+10*w))) % (2^1600)
def fastMass (b x y z w : ℕ) :=
  (projChunk b z w >>> (16*(x+10*y))) % 65536
theorem projectMassEq (b : ℕ) (t : Quad) (h : ∀ i,t i≤9) :
    projectMass b t = fastMass b (t 0) (t 1) (t 2) (t 3) := by
  let m := t 0+10*t 1
  let n := 1600-16*m
  have p := h 0;have q := h 1
  have d : 65536 ∣ (2:ℕ)^n :=
    pow_dvd_pow 2 (show 16≤n by unfold n m;omega)
  have j : (2:ℕ)^1600 = 2^(16*m)*2^n := by rw [←pow_add,show 16*m+n=1600 by unfold n m;omega]
  unfold fastMass projChunk projectMass _root_.Alias29.PairedMatrix.field
  rw [projectAllEq,Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow,j,Nat.mod_mul_right_div_self,
    Nat.mod_mod_of_dvd _ d,Nat.div_div_eq_div_mul,←pow_add]
  rw [show (65536:ℕ)=2^16 by decide,←pow_mul]
  unfold stamp
  rw [show 16*(t 0+10*t 1+100*t 2+1000*t 3) = 1600*(t 2+10*t 3)+16*(t 0+10*t 1) by ring]
#print axioms projectMassEq
#print axioms projectAllEq
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired
