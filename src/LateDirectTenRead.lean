import LateDirectTen
import LateDirectShort

/-! Specialize RateFold, RateFoldEq, RateBoxEq and RateFoldRead to eleven 224-bit digits. -/
namespace Uniform2754.LateProduct.Fast.Ten.Plain
open Alias29 PairLite

def inner (u b e : Nat) (v : Bool) (m d : Mask) (z w : Nat) : Int :=
  let s := starts u b
  let n := e - roleCount m false
  FastRows.total (fun x => FastRows.total (fun y =>
    let mass := FastEnd.fastMass b x y z w
    if mass = 0 then 0 else
    let sign := calcOrient b d x y z w
    if sign = 0 then 0 else
    let p := offer0 b v R x y z w
    let q := offer1 b v R x y z w
    let low := factorAt (decide (0<s)) p + factorAt (decide (1<s)) q
    let a := reserve (m 0) (decide (0<s)) b p * reserve (m 1) (decide (1<s)) b q
    (mass:Int) * (sign * (a * low^n * geom (center b R x y z w) (10-e) : Nat))) 10) 10

def gather (u b e l : Nat) (v : Bool) (m d : Mask) : Int :=
  let s := starts u b
  let f := fall l (roleCount m true) * fall e (roleCount m false)
  if f = 0 then 0 else
  (f:Int) * FastRows.total (fun z => FastRows.total (fun w =>
    let p := offer2 b v R 0 0 z w
    let q := offer3 b v R 0 0 z w
    let high := factorAt (decide (2<s)) p + factorAt (decide (3<s)) q
    let a := reserve (m 2) (decide (2<s)) b p * reserve (m 3) (decide (3<s)) b q
    if a = 0 then 0 else
    inner u b e v m d z w * (a * high^(l-roleCount m true) : Nat)) 10) 10

def quote (u b e l : Nat) (i a c r o : Bool) (tag : Nat) : Int :=
  let m : Mask := fun j => if j.val=0 then i else if j.val=1 then a else if j.val=2 then c else r
  let d : Mask := fun j => if j.val=0 then a else if j.val=1 then c else if j.val=2 then r else o
  let g := fun v => gather u b e l v m d
  if i || a || c || r then (if tag=2 then g false else 0)
  else if tag=0 then 4*g true else if tag=1 then 2*(g false-g true) else 0

def eval (u b e l : Nat) (i o : Bool) (tag : Nat) : Nat :=
  let f := fun a c r => quote u b e l i a c r o tag
  let z := f true true true + f true true false + (f true false true + f true false false) +
    (f false true true + f false true false + (f false false true + f false false false))
  (z % (B^(10-(e+l)+1):Nat)).toNat

end Uniform2754.LateProduct.Fast.Ten.Plain

namespace Uniform2754.LateProduct.Fast.Ten.Plain
open Alias29 PairLite Finset
set_option maxHeartbeats 2300000
set_option maxRecDepth 16000
set_option exponentiation.threshold 16384

theorem series_product (p n : ℕ) :
    series p n * p + 1 = p^(n+1) + series p n := by
  induction n with
  | zero => simp [series]
  | succ n ih =>
    rw [series, pow_succ p (n+1)]
    exact by linear_combination p * ih

theorem geom_eq (p j : ℕ) : geom p j = series (B*p) j := by
  unfold geom
  split
  · rename_i h
    subst p
    cases j <;> simp [series]
  rename_i h
  have hb : 1 < B := by unfold B R; exact one_lt_pow₀ (one_lt_pow₀ (by decide) (by decide)) (by decide)
  have hp : 1 < B*p := hb.trans_le (Nat.le_mul_of_pos_right B (by omega))
  have hB : B = 2^2464 := by unfold B R; rw [← pow_mul]
  have hn : p^(j+1) <<< (2464*(j+1)) = (B*p)^(j+1) := by
    rw [Nat.shiftLeft_eq, pow_mul, ← hB, mul_comm, mul_pow]
  have hd : p <<< 2464 = B*p := by rw [Nat.shiftLeft_eq, ← hB, mul_comm]
  rw [hn, hd]
  have eq : (B*p)^(j+1)-1 = series (B*p) j * (B*p-1) := by
    rw [Nat.mul_sub, mul_one]
    have := series_product (B*p) j
    omega
  rw [eq, Nat.mul_div_cancel _ (by omega)]

theorem total_eq (f : ℕ → ℤ) (n : ℕ) :
    FastRows.total f n = ∑ j ∈ range n, f j := by
  induction n with
  | zero => simp [FastRows.total]
  | succ n ih => rw [FastRows.total, ih, sum_range_succ]

theorem gather_eq (u b e l : ℕ) (v : Bool) (m d : Mask) :
    gather u b e l v m d = summed u b (fun a => if a then l else e) v R B (10-e) m d := by
  have skipLeft (n : ℕ) (x : ℤ) : (if n=0 then 0 else (n:ℤ)*x) = (n:ℤ)*x := by
    split <;> simp_all
  have skipRight (n a : ℕ) (x : ℤ) :
      (if n=0 then 0 else x * ((n*a:ℕ):ℤ)) = x * ((n*a:ℕ):ℤ) := by
    split <;> simp_all
  simp only [gather, summed, totalCost, inner, total_eq, skipLeft, skipRight]
  conv_rhs =>
    rw [sum_comm]
    arg 2; ext y
    rw [sum_comm]
    arg 2; ext z
    rw [sum_comm]
  conv_rhs =>
    rw [sum_comm]
    arg 2; ext z
    rw [sum_comm]
    arg 2; ext w
    rw [sum_comm]
  simp only [mul_sum, sum_mul]
  refine sum_congr rfl fun z _ => sum_congr rfl fun w _ =>
    sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  simp only [calcTerm, power, geom_eq, pow_zero, if_true, Bool.false_eq_true, if_false]
  simp only [show ∀ n a : ℕ, (if n=0 then 1 else a^n) = a^n by
    intro n a; split <;> simp_all, Nat.cast_mul, Nat.cast_one]
  unfold offer2 offer3
  split_ifs <;> simp_all only [Nat.cast_zero, mul_zero, zero_mul, one_mul] <;> ring

end Uniform2754.LateProduct.Fast.Ten.Plain

namespace Uniform2754.LateProduct.Fast.Ten
open Alias29 PairLite Finset
open Box (side)
set_option maxHeartbeats 2800000
set_option maxRecDepth 16000

theorem total_eq (f : ℕ → ℤ) (n : ℕ) :
    FastRows.total f n = ∑ j ∈ range n, f j := by
  induction n with
  | zero => simp [FastRows.total]
  | succ n ih => rw [FastRows.total, ih, sum_range_succ]

theorem side_eq (b : ℕ) (a : Bool) (f : ℕ → ℤ) :
    side b a f = ∑ j ∈ range 10, signAxis a (decide (j ≤ FastRows.cap b)) * f j := by
  let n := FastRows.cap b + 1
  have hn : n ≤ 10 := by unfold n FastRows.cap; split_ifs <;> decide
  let g := fun j => signAxis a (decide (j ≤ FastRows.cap b)) * f j
  have lo : ∑ j ∈ range n, g j = ∑ j ∈ range n, signAxis a true * f j := by
    apply sum_congr rfl
    intro j hj
    have h : j ≤ FastRows.cap b := Nat.le_of_lt_succ (mem_range.mp hj)
    simp [g,h]
  have hi : ∑ j ∈ range (10-n), g (n+j) =
      ∑ j ∈ range (10-n), signAxis a false * f (n+j) := by
    apply sum_congr rfl
    intro j _
    have h : ¬ n+j ≤ FastRows.cap b := by unfold n; omega
    simp [g,h]
  change _ = ∑ j ∈ range 10, g j
  conv_rhs => rw [← Nat.add_sub_of_le hn, sum_range_add, lo, hi]
  cases a <;> simp [side, total_eq, signAxis, n, sum_neg_distrib]
  ring

private abbrev flags (i a c r : Bool) : Mask :=
  fun j => if j.val=0 then i else if j.val=1 then a else if j.val=2 then c else r

theorem point_eq (u b e : ℕ) (v i a c r : Bool) (z w x y : ℕ) :
    point u b e v i a z w x y =
      let s := starts u b
      let p := offer0 b v R x y z w
      let q := offer1 b v R x y z w
      FastEnd.fastMass b x y z w *
        (reserve i (decide (0<s)) b p * reserve a (decide (1<s)) b q) *
        base u b e v x y z w (e-roleCount (flags i a c r) false) := by
  have pick (g : ℕ → ℕ) :
      (if i then if a then g (e-4) else g (e-2) else if a then g (e-2) else g e) =
        g (e-roleCount (flags i a c r) false) := by cases i <;> cases a <;> rfl
  by_cases h : FastEnd.fastMass b x y z w = 0
  · simp only [point,h,if_true,zero_mul]
  simp only [point, h, if_false, pick]

theorem inner_eq (u b e : ℕ) (v i a c r o : Bool) (z w : ℕ) :
    signAxis o (decide (w ≤ FastRows.cap b)) * (signAxis r (decide (z ≤ FastRows.cap b)) *
      inner u b e v i a c z w) =
      Plain.inner u b e v (flags i a c r) (flags a c r o) z w := by
  simp only [inner, side_eq, Plain.inner, total_eq, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [point_eq u b e v i a c r]
  have eq : calcOrient b (flags a c r o) x y z w =
      signAxis a (decide (x ≤ FastRows.cap b)) * (signAxis c (decide (y ≤ FastRows.cap b)) *
      (signAxis r (decide (z ≤ FastRows.cap b)) * signAxis o (decide (w ≤ FastRows.cap b)))) := rfl
  simp only [eq, base, show flags i a c r 0 = i by rfl, show flags i a c r 1 = a by rfl,
    Nat.cast_mul]
  by_cases h : FastEnd.fastMass b x y z w = 0
  · simp only [h, if_true, Nat.cast_zero, zero_mul, mul_zero]
  simp only [h, if_false]
  have skip (s n p : ℤ) : (if n=0 then 0 else s*(n*p)) = s*(n*p) := by
    split <;> simp_all only [zero_mul, mul_zero]
  rw [skip]
  ring

theorem gather_eq (u b e l : ℕ) (v i a c r o : Bool) :
    gather u b e l v i a c r o =
      Plain.gather u b e l v (flags i a c r) (flags a c r o) := by
  simp only [gather, Plain.gather, side_eq, total_eq, mul_sum]
  simp only [← show flags i a c r = (fun j => if j.val=0 then i else if j.val=1 then a else if j.val=2 then c else r) by rfl]
  split
  · rfl
  rw [sum_comm]
  refine sum_congr rfl fun z _ => sum_congr rfl fun w _ => ?_
  rw [← inner_eq u b e v i a c r o z w]
  simp only [mul_ite, mul_zero, mul_assoc]

theorem eval_eq (u b e l : ℕ) (i o : Bool) (t : ℕ) :
    eval u b e l i o t = Plain.eval u b e l i o t := by
  simp only [eval, Plain.eval, quote, Plain.quote, gather_eq]

end Uniform2754.LateProduct.Fast.Ten

namespace Uniform2754.LateProduct.Fast.Ten.Plain
open Short2755.Primary.RootGame.Alias29.Reentry
open Paired Paired.RapidRank Paired.Forest.Single.Prefix
open Alias29 Finset
set_option maxHeartbeats 2800000
set_option maxRecDepth 16000
set_option exponentiation.threshold 1024

theorem gather_nat (u b e l : ℕ) (v : Bool) (m d : PairLite.Mask) :
    gather u b e l v m d =
      (PairLite.gathered u b (lanes e l) v R B (10-e) m d : ℤ) := by
  rw [gather_eq, gatheredBits]
  have h := sumPower u b (lanes e l) v R B (10-e) (fromBits m) (fromBits d)
  simp only [fromBits, Equiv.apply_symm_apply, ← natLift, ← Nat.cast_pow,
    ← Nat.cast_mul, ← Nat.cast_sum] at h
  exact h.symm

theorem thin (u b e l : ℕ) (m d : PairLite.Mask) :
    PairLite.gathered u b (lanes e l) true R B (10-e) m d ≤
    PairLite.gathered u b (lanes e l) false R B (10-e) m d := by
  rw [gatheredBits, gatheredBits, poly, poly]
  exact sum_le_sum fun j _ => Nat.mul_le_mul_right _ (thinCode u b j (lanes e l) R _ _)

theorem quote_nat (u b e l : ℕ) (i a c r o : Bool) (t : ℕ) :
    quote u b e l i a c r o t =
      (Raw.quoted u b (lanes e l) R B (10-e) i a c r o t : ℤ) := by
  simp only [quote, Raw.quoted, gather_nat]
  split_ifs <;> simp only [Nat.cast_zero, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (thin u b e l _ _)]

theorem matrix_poly (u b e l L : ℕ) (i o : Bool) (t : Fin 3) :
    Raw.matrix u b e l R B L i o t.val =
      poly (L+1) B (fun k => Mixed.Kernel.channelEval u b k (lanes e l) i o t R) :=
  Mixed.Kernel.matrixEq u b e l R B L i o t

theorem cut (f : ℕ → ℕ) (n a : ℕ) (h : poly n B f < B^n) :
    poly (n+a) B f % B^n = poly n B f := by
  unfold poly at *
  rw [sum_range_add]
  have dv : B^n ∣ ∑ j ∈ range a, f (n+j) * B^(n+j) :=
    dvd_sum fun j _ => dvd_mul_of_dvd_right (pow_dvd_pow B (by omega)) _
  rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd dv, add_zero, Nat.mod_mod, Nat.mod_eq_of_lt h]

theorem eval_raw (u b e l : ℕ) (i o : Bool) (t : ℕ) :
    eval u b e l i o t = Raw.matrix u b e l R B (10-e) i o t % B^(10-(e+l)+1) := by
  simp only [eval, quote_nat, ← Nat.cast_add, ← Int.natCast_emod, Int.toNat_natCast]
  rfl

theorem eval_eq {u b e l t : ℕ} {i o : Bool} (h : e+l ≤ 10) (ht : t < 3) :
    eval u b e l i o t = Raw.matrix u b e l R B (10-(e+l)) i o t := by
  let tag : Fin 3 := ⟨t, ht⟩
  rw [eval_raw, matrix_poly u b e l (10-e) i o tag, matrix_poly u b e l (10-(e+l)) i o tag,
    show 10-e+1 = (10-(e+l)+1)+l by omega]
  apply cut
  apply polyBound
  intro k hk
  rw [← Mixed.Kernel.channelPoly]
  have small := ShortBand.small (u := u) (b := b) (e := e) (l := l) (k := k) (by omega) i o tag
  rw [← Mixed.Kernel.channelPoly] at small
  apply (polyDigits _ R _ small).trans_le
  exact Nat.pow_le_pow_right (by unfold R; decide) (by
    simp only [populationSize, lanes, if_true, Bool.false_eq_true, if_false]
    omega)

end Uniform2754.LateProduct.Fast.Ten.Plain

namespace Uniform2754.LateProduct.Fast.Ten
set_option exponentiation.threshold 4096

def read (u b k e l : ℕ) (i o : Bool) (t s : ℕ) :=
  let z := eval u b e l i o t
  let a := (z >>> (2464*k)) &&& (2^2464-1)
  (a >>> (224*s)) &&& (2^224-1)

theorem read_eq {u b k e l s : ℕ} {i o : Bool} (t : Fin 3)
    (h : k+e+l ≤ 10) (hs : s ≤ k+e+l) :
    read u b k e l i o t.val s = Direct.rate u b k e l i o t.val s := by
  have hB : B = 2^2464 := by unfold B R; rw [← pow_mul]
  rw [← Direct.short_eq t h hs, read, eval_eq, Plain.eval_eq (e := e) (l := l) (by omega) t.isLt, hB]
  rfl

end Uniform2754.LateProduct.Fast.Ten
