import HighTail
namespace Short2755.Primary.RootGame.HighTail
open Windows Distinct CountCert Finset
open _root_.Short2755.Primary.Grid.Join.Measure
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
set_option exponentiation.threshold 10000

theorem exactRange (p : ℚ) (f : ℕ → ℚ) (cut : ∀ j, 128 < j → f j = 0) (n i : ℕ) :
    single p f n i = ∑ j ∈ range 129, prob n p j * f (i+j) := by
  induction n generalizing i with
  | zero =>
    rw [single, sum_range_succ']
    simp [prob, Nat.choose_eq_zero_of_lt (Nat.succ_pos _)]
  | succ n ih =>
    rw [single, ih, ih]
    have a : prob (n+1) p 0 = (1-p)*prob n p 0 := by
      simp [prob,pow_succ,mul_comm]
    rw [sum_range_succ' (fun j => prob (n+1) p j * f (i+j)),a]
    rw [sum_range_succ' (fun j => prob n p j * f (i+j))]
    rw [sum_range_succ (fun j => prob n p j * f (i+1+j)),cut (i+1+128) (by omega)]
    simp only [mul_zero,add_zero, mul_add, mul_sum]
    rw [add_right_comm, ←sum_add_distrib, mul_assoc (1-p) (prob n p 0)]
    congr 1
    apply sum_congr rfl
    intro j _
    rw [pascal, show i+1+j = i+(j+1) by omega]
    ring

open Second
def units (k j : ℕ) :=
  if j < 29 then 0 else if j ≤ 64 then at2 Mt k j else
  if j ≤ 80 then at2 Mf k 0 else if j ≤ 96 then at2 Mf k 1 else at2 Mf k 2

theorem convertSm (n : ℕ) (f : ℕ → ℕ) : sm n f = ∑ j ∈ range n, f j := by
  induction n with
  | zero => simp [sm]
  | succ n ih =>
    unfold sm at *
    rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil,ih,sum_range_succ]

theorem tableSum [Data] (k : ℕ) :
    (∑ j ∈ range 129, wy 1 k j * units k j) = Cap.byLoad k := by
  let f := fun j => wy 1 k j * units k j
  have a : (∑ j ∈ range 29, f j) = 0 :=
    sum_eq_zero fun i h => by simp only [f,units,if_pos (mem_range.mp h),mul_zero]
  have e : (∑ j ∈ range 129, f j) =
      (∑ j ∈ range 29, f j) + (∑ j ∈ range 36, f (29+j)) +
      (∑ j ∈ range 16, f (65+j)) + (∑ j ∈ range 16, f (81+j)) +
      (∑ j ∈ range 32, f (97+j)) := by
    rw [show 129 = 97+32 by decide,sum_range_add,show 97 = 81+16 by decide,
      sum_range_add,show 81 = 65+16 by decide,sum_range_add,
      show 65 = 29+36 by decide,sum_range_add]
  refine e.trans ?_
  rw [a,zero_add,Cap.byLoad,far]
  simp only [convertSm,mul_one,sum_mul,←add_assoc]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_) ?_
  all_goals
    apply sum_congr rfl
    intro j hj
    have h := mem_range.mp hj
    unfold f units
    split_ifs <;> first | rfl | omega

#print axioms exactRange
#print axioms tableSum
end
end Short2755.Primary.RootGame.HighTail
