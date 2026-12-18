import Alias29ContactsPairSignedCode
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Contacts Paths Finset _root_.Alias29.CDF
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 10800

def masksEquiv : Mask ≃ Masks.Mask where
  toFun d i := decide (i∈d)
  invFun x := univ.filter fun i => x i
  left_inv d := by ext i;simp
  right_inv x := by funext i;simp

theorem orientTotal (x : Masks.Mask) :
    ∑ d : Mask, orientInt d x = if x=(fun _ => false) then 1 else 0 := by
  let f (i : Fin 4) (a : Bool) : ℤ :=
    if a then if x i then 1 else 0 else if x i then -1 else 1
  have z (d : Mask) : orientInt d x = ∏ i, f i (masksEquiv d i) := by
    unfold orientInt
    apply prod_congr rfl
    intro i _
    simp [f,masksEquiv]
  simp_rw [z]
  rw [masksEquiv.sum_comp (fun y => ∏ i, f i (y i)),←Fintype.prod_sum f]
  split
  · rename_i h;subst x;simp [f]
  rename_i h
  obtain ⟨i,t⟩ := Function.ne_iff.mp h
  apply prod_eq_zero (mem_univ i)
  simp [f,Bool.eq_true_of_not_eq_false t]

variable (u b k : ℕ) (n : Bool → ℕ) (m : Mask) (v : Bool) (R : ℕ)

def freeCode := radix b * codeTerm u b k n m v (fun _ => cap b+1) R
theorem intTotal : ∑ d, integralCode u b k n m v d R = (freeCode u b k n m v R:ℤ) := by
  unfold integralCode
  rw [sum_comm]
  conv_lhs =>
    arg 2;ext y
    rw [sum_comm]
  simp only [←sum_mul,orientTotal,ite_mul,one_mul,zero_mul,sum_ite_eq',mem_univ,if_true]
  have e (y : Fin (radix b)) : testRank b y (fun _ => false) = fun _ => cap b+1 := by funext i;rfl
  simp [e,freeCode]
theorem natTotal : ∑ d, natCode u b k n m v d R = freeCode u b k n m v R := by
  have t := intTotal u b k n m v R
  apply Nat.cast_injective (R:=ℚ)
  have y := congrArg (fun a : ℤ => (a:ℚ)) t
  simp only [Int.cast_sum,panelInt,Int.cast_natCast] at y
  simpa only [Nat.cast_sum,natEq] using y
#print axioms natTotal
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired
