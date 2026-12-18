import HighRange
namespace Short2755.Primary.RootGame.HighTail
open Windows Distinct CountCert Finset
open _root_.Short2755.Primary.Grid.Join.Measure
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
set_option exponentiation.threshold 10000

open Second
def fraction (k : Fin 3) (j : ℕ) :=
  if j ≤ 128 then (units k j:ℚ)/2^200 else 0

theorem middle (r : Row) (hr : r ∈ tightTable) (k : Fin 3)
    {V : ℚ} (hl : Zm ≤ V) (hu : V ≤ Z) :
    single (rate V k) (fraction k) (2^40+r.cap) 0 ≤
      (@Cap.byLoad (Cap.rowData r) k:ℚ)/2^320 := by
  rw [exactRange _ (fraction k) (fun j hj => by simp only [fraction,if_neg (not_le.mpr hj)]),←@tableSum (Cap.rowData r) k,Nat.cast_sum,sum_div]
  apply sum_le_sum
  intro i hi
  rw [Nat.zero_add,fraction,if_pos (show i ≤ 128 from Nat.le_of_lt_succ (mem_range.mp hi))]
  refine (mul_le_mul_of_nonneg_right (massBound r hr k i (Nat.le_of_lt_succ (mem_range.mp hi)) hl hu)
    (by positivity : 0 ≤ (units k i:ℚ)/2^200)).trans_eq ?_
  rw [mass,Nat.cast_mul]
  ring

theorem lastTail (r : Row) (hr : r ∈ tightTable) (k : Fin 3)
    {V : ℚ} (hl : Zm ≤ V) (hu : V ≤ Z) :
    single (rate V k) (fun j => if 129 ≤ j then 1 else 0) (2^40+r.cap) 0 ≤
      @Second.last (Cap.rowData r) 1 := by
  have ctl := (control hl hu k).1
  have z : (0:ℚ) < Zm := by decide +kernel
  have b : rate V k ≤ 36/(Zm:ℚ) := by
    have s : (slot k:ℚ) ≤ 36 := by fin_cases k <;> decide +kernel
    exact (div_le_div_of_nonneg_left (Nat.cast_nonneg _) z hl).trans (div_le_div_of_nonneg_right s z.le)
  have d : 2^40+r.cap = @Second.LD (Cap.rowData r) := by
    unfold Second.LD NW
    rw [(Cap.table r hr).1]
  apply (tail ctl.lo (ctl.hi.trans (by norm_num)) _ 129).trans
  rw [d]
  unfold Second.last
  rw [show Y 1 = Zm by rfl]
  push_cast
  refine (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) ctl.lo)
      (mul_le_mul_of_nonneg_left b (Nat.cast_nonneg _)) _) (by positivity)).trans_eq ?_
  rw [←mul_div_assoc,div_pow]
  ring

def bound (k : Fin 3) (j : ℕ) := fraction k j + if 129 ≤ j then 1 else 0
theorem boundPrice (r : Row) (hr : r ∈ tightTable) (k : Fin 3)
    {V : ℚ} (hl : Zm ≤ V) (hu : V ≤ Z) :
    single (rate V k) (bound k) (2^40+r.cap) 0 ≤
      (@Cap.byLoad (Cap.rowData r) k:ℚ)/2^320 + @Second.last (Cap.rowData r) 1 := by
  unfold bound
  rw [linear]
  exact add_le_add (middle r hr k hl hu) (lastTail r hr k hl hu)
#print axioms boundPrice
end
end Short2755.Primary.RootGame.HighTail
