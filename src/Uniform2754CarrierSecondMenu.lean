import Uniform2754CarrierSecond
import Uniform2754CarrierTerminalWords
import Uniform2754CarrierCheckedRow
import Uniform2754CarrierShift

/-! Day 28 keeps the unused demand y separate. Decode the old a
coordinate x from the previous cap and charge the menu at v=b-x. -/
namespace Uniform2754.CarrierDerivative
open Finset Polynomial CarrierPacked
noncomputable section

structure SecondMenu where
  menu : Checked
  group : ℕ
  weights : ℕ → ℕ
  codes : ℕ → ℕ → ℕ

namespace SecondMenu

def atSeed (r : SecondMenu) (x i h : ℕ) :=
  if r.group = demandGroup h then field (r.codes x i / 2^(20*h)) else 0

def seed (r : SecondMenu) (H x i h : ℕ) : ℚ :=
  if h ≤ H then r.atSeed x i h else 0

def coeffs (r : SecondMenu) (H x i : ℕ) :=
  reversed (fun h => r.atSeed x i h * h.factorial * 512^(H-h)) (H+1)

theorem seed_enc (r : SecondMenu) (H x i : ℕ) :
    Enc H (polynomial (r.coeffs H x i)) (liftRow H (r.seed H x i)) := by
  constructor
  · intro y hy
    simp [liftRow,seed,Nat.not_le_of_lt hy]
  · intro y hy
    rw [coeff_seed,coeffs,reversed_read _ _ _ hy,Option.getD_some,liftRow,seed,if_pos hy,
      unitAt,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
      show (512:ℚ) = 256*2 by norm_num,mul_pow]
    ac_rfl

def a (r : SecondMenu) := r.menu.input.a

def poly (r : SecondMenu) (H b : ℕ) :=
  secondPoly r.a b r.weights r.menu.input.price (range 29)
    (fun x i => polynomial (r.coeffs H x i))

def fee (r : SecondMenu) (H b : ℕ) :=
  secondRow r.a b r.weights r.menu.input.price (range 29) (r.seed H)

theorem encoded (r : SecondMenu) (H b : ℕ) :
    Enc H (r.poly H b) (liftRow H (r.fee H b)) :=
  second_enc r.a b r.weights r.menu.input.price (range 29)
    (F:=fun x i => polynomial (r.coeffs H x i)) (p:=r.seed H)
    (fun x _ i _ y hy => by simp [seed,Nat.not_le_of_lt hy])
    (fun x _ i _ => r.seed_enc H x i)

def base (r : SecondMenu) (H B x : ℕ) :=
  total (fun i => r.weights i * (horner B (r.coeffs H x i) * (B+1)^(r.a-i))) (r.a+1)

def value (r : SecondMenu) (H B b : ℕ) :=
  total (fun v => r.base H B (b-v) * r.menu.run v (B*512)) (b+1)

theorem eval_poly (r : SecondMenu) (H B b : ℕ) :
    (r.poly H b).eval B = r.value H B b := by
  simp only [poly,secondPoly,rankPoly,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_seed,
    eval_add,eval_one,eval_X,value,base,total_eq,r.menu.valid]
  refine sum_congr rfl fun v _ => congrArg (_ * ·) (sum_congr rfl fun l _ => ?_)
  rw [mul_assoc,← mul_pow,show 2*(B*256)=B*512 by ring]

def run (H B b : ℕ) : List SecondMenu → ℕ
  | [] => 0
  | r::rs => r.value H B b + run H B b rs

def series (H b : ℕ) : List SecondMenu → ℕ[X]
  | [] => 0
  | r::rs => r.poly H b + series H b rs

def cost (H b y : ℕ) : List SecondMenu → ℚ
  | [] => 0
  | r::rs => r.fee H b y + cost H b y rs

theorem eval_series (H B b : ℕ) (rs : List SecondMenu) :
    (series H b rs).eval B = run H B b rs := by
  induction rs with
  | nil => simp [series,run]
  | cons r rs ih => rw [series,run,eval_add,eval_poly,ih]

theorem repr (H b : ℕ) (rs : List SecondMenu) :
    Enc H (series H b rs) (liftRow H (fun y => cost H b y rs)) := by
  induction rs with
  | nil => constructor <;> intros <;> simp [series,cost,liftRow]
  | cons r rs ih =>
    constructor
    · intro y hy
      simpa only [liftRow,cost,mul_add,add_zero] using
        congrArg₂ (· + ·) ((r.encoded H b).support y hy) (ih.support y hy)
    · intro y hy
      rw [series,coeff_add,Nat.cast_add,(r.encoded H b).repr y hy,ih.repr y hy]
      simp only [liftRow,cost,mul_add]

theorem bound {H B b n : ℕ} (rs : List SecondMenu) (q : ℕ → ℕ)
    (guard : run H 1 b rs < B) (paid : columnCheck H B n (run H B b rs) q = true)
    (y : ℕ) (hy : y < n) (le : y ≤ H) : cost H b y rs ≤ q y := by
  exact column_bound (repr H b rs) (by rw [eval_series]; exact guard)
    (by rw [eval_series]; exact paid) y hy le

#print axioms bound
end SecondMenu
end
end Uniform2754.CarrierDerivative
