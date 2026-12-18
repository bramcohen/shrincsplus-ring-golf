import Uniform2754SmallPotential
import Uniform2754ChainCompactMixBridge
namespace Uniform2754.ChainCompact.Mix
open Uniform2754.Small
set_option maxHeartbeats 1000000
set_option maxRecDepth 15000
set_option exponentiation.threshold 100000

def divisor (m : ℕ) := denBase * (32768*1445)^m * 2^244

theorem denominator_eq (m : ℕ) (h : m ≤ 6) :
    denominator = rowScale m * (4 * 100^17 * divisor m) := by
  unfold denominator common rowScale divisor
  rw [Nat.sub_zero,show (32768*1445:ℕ)^6 =
    (32768*1445:ℕ)^(6-m) * (32768*1445:ℕ)^m by rw [←pow_add,Nat.sub_add_cancel h]]
  ring

theorem cancel (m x : ℕ) (h : m ≤ 6) :
    ((rowScale m * x:ℕ):ℚ)/denominator = x/((4:ℚ)*100^17*divisor m) := by
  have nz : (rowScale m:ℚ) ≠ 0 := by unfold rowScale; positivity
  rw [denominator_eq m h,Nat.cast_mul,Nat.cast_mul,mul_div_mul_left _ _ nz]
  push_cast
  norm_num

theorem regular (p : Input) (i t : ℕ) (ht : t ≤ 4) :
    P p i 0 t = (Cell.total (detail p 0 t 0) i:ℚ) / divisor t := by
  simp only [P,unitPrice,localNum,Nat.add_zero,not_lt.mpr ht,if_false,Nat.zero_ne_one]
  rw [Nat.mul_assoc,cancel _ _ (by omega)]
  push_cast
  ring_nf

theorem special (p : Input) (i : ℕ) :
    offers p i 1 0 true = (Cell.total (detail p 1 1 0) i:ℚ) / divisor 1 := by
  simp only [offers,if_true,taggedW]
  rw [Nat.mul_assoc, Nat.mul_assoc,cancel _ _ (by decide)]
  push_cast
  ring_nf

theorem bumped (p : Input) (i t : ℕ) (ht : t ≤ 3) :
    P p i 1 t =
      (spike (Cell.total (detail p 1 t 1) i) (Cell.total (detail p 2 t 1) i)
        (Cell.total (detail p 5 t 1) i) (Cell.total (detail p 6 t 1) i) : ℚ) /
      (4*divisor (t+1)) := by
  simp only [P,unitPrice,localNum,show ¬4 < t+1 by omega,if_false,if_true]
  rw [Nat.mul_assoc,cancel _ _ (by omega)]
  push_cast
  ring_nf

theorem shifted (p : Input) (i t l : ℕ) (h : 4 < t+l) (hm : t+l ≤ 6) :
    P p i l t =
      4^l * ((Mix.waived p t l:ℚ)/100^17) / divisor (t+l) := by
  simp only [P,unitPrice,localNum,h,if_true]
  rw [Nat.mul_assoc, Nat.mul_assoc,cancel _ _ hm]
  push_cast
  field_simp

def spillSum (p : Input) (t l : ℕ) (o : Outcome) : ℚ :=
  rawMass o * (p.T (next start t l o).k : ℚ) * ((111:ℚ)/100)^debit start l o

theorem spillSum_eq (p : Input) (t l : ℕ) (h : validSpill p t l = true) :
    (Mix.waived p t l:ℚ)/100^17 = ((p.rows 0 (t+l)).map (spillSum p t l)).sum := by
  unfold Mix.waived
  unfold validSpill at h
  generalize p.rows 0 (t+l) = os at h ⊢
  induction os with
  | nil => simp
  | cons a os ih =>
    simp only [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at h
    simp only [List.map_cons,List.sum_cons,Nat.cast_add,add_div,ih h.2,
      spill_value _ _ _ _ _ _ h.1.2,spillSum]

theorem factor_eq (s : State) (t l : ℕ) (o : Outcome) (d : ℚ) :
    d^debit s l o =
    factor d (next s t l o).x (next s t l o).y (next s t l o).h (next s t l o).w := by
  simp only [debit,next,factor]
  rw [←pow_mul,←pow_add,show s.x+s.y+o.a+o.b = s.y+o.b+o.a+s.x by omega]

def tailMass (p : Input) (t l : ℕ) (o : Outcome) : ℚ :=
  let z := next start t l o
  rawMass o * (p.T z.k : ℚ) * factor (111/100) z.x z.y z.h z.w

theorem spill_price (p : Input) (i t l : ℕ) (h : 4 < t+l) (hm : t+l ≤ 6)
    (hv : validSpill p t l = true) :
    P p i l t =
      4^l * ((p.rows 0 (t+l)).map (tailMass p t l)).sum / divisor (t+l) := by
  have e : spillSum p t l = tailMass p t l := by
    funext o
    unfold spillSum tailMass
    rw [factor_eq start t l o]
  rw [shifted p i t l h hm,spillSum_eq p t l hv,e]

#print axioms spill_price
#print axioms regular
#print axioms special
#print axioms bumped
#print axioms shifted
#print axioms spillSum_eq
end Uniform2754.ChainCompact.Mix
