import Uniform2754RimArithmeticEndReducedRanks
import Uniform2754RimArithmeticDefPack
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.GuardReduce
open Polynomial
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000

def radix : ℕ := 2^464
abbrev Atom := (ℕ × ℕ) × ℤ

def part (neg : Bool) (w : ℤ) := (if neg then -w else w).toNat

noncomputable def poly (neg : Bool) (d : ℕ) (L : Data) : Polynomial ℕ :=
  (L.map fun z => C (part neg z.2) * (C z.1.2 * X + C z.1.1)^d).sum

def pack (neg : Bool) (d B : ℕ) : Data → ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun z _ r =>
    Nat.add (Nat.mul (part neg z.2) (Nat.pow (Nat.add z.1.1 (Nat.mul z.1.2 B)) d)) r)

theorem pack_eq (neg : Bool) (d B : ℕ) (L : Data) :
    pack neg d B L = (poly neg d L).eval B := by
  induction L with
  | nil => simp [pack,poly]
  | cons z L ih =>
    change part neg z.2 * (z.1.1+z.1.2*B)^d + pack neg d B L = _
    rw [ih]
    simp only [poly,List.map_cons,List.sum_cons,eval_add,eval_mul,eval_pow,eval_C,eval_X,
      add_comm z.1.1]

def major (neg : Bool) (L : Data) :=
  (L.map fun z => part neg z.2 * (z.1.1+z.1.2+1)^34).sum

theorem major_le (neg : Bool) (d : ℕ) (hd : d ≤ 34) (L : Data) :
    (poly neg d L).eval 1 ≤ major neg L := by
  rw [←pack_eq]
  induction L with
  | nil => exact Nat.le_refl _
  | cons z L ih =>
    change part neg z.2 * (z.1.1+z.1.2*1)^d + pack neg d 1 L ≤ _
    rw [major,List.map_cons,List.sum_cons,mul_one]
    refine Nat.add_le_add (Nat.mul_le_mul_left _ ?_) ih
    exact (Nat.pow_le_pow_left (Nat.le_succ _) _).trans
      (Nat.pow_le_pow_right (Nat.succ_pos _) hd)

private theorem line (a b c h : ℕ) :
    ((C b * X + C a)^(c+h) : Polynomial ℕ).coeff h =
      (c+h).choose h * a^c * b^h := by
  have e : ((C b * X + C a)^(c+h) : Polynomial ℕ) =
      ((X+C a)^(c+h)).comp (C b * X) := by
    rw [pow_comp,add_comp,X_comp,C_comp]
  rw [e,comp_C_mul_X_coeff,coeff_X_add_C_pow,Nat.cast_id,mul_comm _ ((c+h).choose h),
    Nat.add_sub_cancel]

theorem diff (c h : ℕ) (L : Data) :
    (((poly false (c+h) L).coeff h : ℕ) : ℤ) - ((poly true (c+h) L).coeff h : ℤ) =
      ((c+h).choose h : ℤ) * moment L c h := by
  induction L with
  | nil => simp [poly,moment,Pool.eval_nil]
  | cons z L ih =>
    have hw : (part false z.2 : ℤ) - (part true z.2 : ℤ) = z.2 := by
      simp only [part,Bool.false_eq_true,↓reduceIte]
      omega
    have add (b : Bool) :
        (poly b (c+h) (z::L)).coeff h =
        part b z.2 * ((c+h).choose h * z.1.1^c * z.1.2^h) +
          (poly b (c+h) L).coeff h := by
      simp only [poly,List.map_cons,List.sum_cons,coeff_add,coeff_C_mul,line]
    rw [add,add,Nat.cast_add,Nat.cast_add,add_sub_add_comm,ih]
    simp only [Nat.cast_mul,Nat.cast_pow,←sub_mul,hw,moment,Pool.eval_cons]
    ring

def read (p q c h : ℕ) : ℤ :=
  (((p / radix^h % radix : ℕ) : ℤ) - ((q / radix^h % radix : ℕ) : ℤ)) / (c+h).choose h

theorem read_eq (c h : ℕ) (L : Data) (hd : c+h ≤ 34)
    (bound : ∀ b, major b L < radix) :
    read (pack false (c+h) radix L) (pack true (c+h) radix L) c h = moment L c h := by
  have e (b : Bool) := packed_digit h radix (poly b (c+h) L)
    (lt_of_le_of_lt (major_le b _ hd L) (bound b))
  rw [read,pack_eq,pack_eq,e,e,diff,Int.mul_ediv_cancel_left]
  exact_mod_cast (Nat.choose_pos (by omega : h ≤ c+h)).ne'

#print axioms read_eq
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.GuardReduce
