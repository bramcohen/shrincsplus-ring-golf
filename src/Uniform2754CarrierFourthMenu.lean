import Uniform2754CarrierSecondMenu
import Uniform2754CarrierScatter

/-! Day 20 takes the input moment at current reuse t and future reuse
x. The input load is i+d+t and the output demand is M=d+v. -/
namespace Uniform2754.CarrierDerivative
open Polynomial Finset CarrierPacked
noncomputable section

structure FourthMenu where
  menu : Checked
  group : ℕ
  demand : ℕ
  weights : ℕ → ℕ
  codes : ℕ → ℕ → ℕ → ℕ

namespace FourthMenu

def a (r : FourthMenu) := r.menu.input.a

def prior (r : FourthMenu) (d x i t : ℕ) :=
  field (r.codes i d x / 2^(20*t))

def seed (r : FourthMenu) (L d x i t : ℕ) : ℚ :=
  if i+d+t ≤ L then r.prior d x i t else 0

def coeffs (r : FourthMenu) (L d x i : ℕ) :=
  reversed (fun t => if i+d+t ≤ L then
    r.prior d x i t * t.factorial * 512^(L-t) else 0) (L+1)

theorem seed_enc (r : FourthMenu) (L d x i : ℕ) :
    Enc L (polynomial (r.coeffs L d x i)) (liftRow L (r.seed L d x i)) := by
  constructor
  · intro t ht
    simp [liftRow,seed,show ¬i+d+t ≤ L by omega]
  · intro t ht
    rw [coeff_seed,coeffs,reversed_read _ _ _ ht,Option.getD_some,liftRow,seed]
    split
    · rw [unitAt,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
        show (512:ℚ) = 256*2 by norm_num,mul_pow]
      ac_rfl
    · simp

def poly (r : FourthMenu) (L v x : ℕ) :=
  rankPoly r.a r.weights (fun i => polynomial (r.coeffs L (r.demand-v) x i)) *
    ∑ l ∈ range 29, C (r.menu.input.price v l * 2^l) * (X * C 256)^l

def fee (r : FourthMenu) (L v x y : ℕ) :=
  ∑ l ∈ range 29, (r.menu.input.price v l : ℚ) *
    diff l (mix (1/512) r.a (fun i => r.weights i) (r.seed L (r.demand-v) x)) y

theorem encoded (r : FourthMenu) (L v x : ℕ) :
    Enc L (r.poly L v x) (liftRow L (r.fee L v x)) :=
  later_slots r.a r.weights (r.menu.input.price v) (range 29)
    (F:=fun i => polynomial (r.coeffs L (r.demand-v) x i)) (p:=r.seed L (r.demand-v) x)
    (fun i _ t ht => by simp [seed,show ¬i+(r.demand-v)+t ≤ L by omega])
    (fun i _ => r.seed_enc L (r.demand-v) x i)

def value (r : FourthMenu) (L B v x : ℕ) :=
  (total (fun i => r.weights i *
    (horner B (r.coeffs L (r.demand-v) x i) * (B+1)^(r.a-i))) (r.a+1)) *
    r.menu.run v (B*512)

theorem eval_poly (r : FourthMenu) (L B v x : ℕ) :
    (r.poly L v x).eval B = r.value L B v x := by
  simp only [poly,rankPoly,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_seed,
    eval_add,eval_one,eval_X,value,total_eq,r.menu.valid]
  refine congrArg (_ * ·) (sum_congr rfl fun l _ => ?_)
  rw [mul_assoc,← mul_pow,show 2*(B*256)=B*512 by ring]

def active (v x : ℕ) (rs : List FourthMenu) := rs.filter fun r => decide (v+x ≤ r.demand)

def run (L B v x : ℕ) (rs : List FourthMenu) :=
  ((active v x rs).map fun r => r.value L B v x).sum

def cost (L v x : ℕ) (rs : List FourthMenu) :=
  ((active v x rs).map fun r => r.fee L v x 0).sum

def digit (L B : ℕ) (rs : List FourthMenu) (v x : ℕ) := run L B v x rs / B^L % B

theorem read (L B v x : ℕ) (rs : List FourthMenu) (guard : run L 1 v x rs < B) :
    (digit L B rs v x : ℚ) = 512^L * cost L v x rs := by
  let F := fun xs : List FourthMenu => (xs.map fun r => r.poly L v x).sum
  have rep (xs : List FourthMenu) : Enc L (F xs)
      (liftRow L (fun t => (xs.map fun r => r.fee L v x t).sum)) := by
    induction xs with
    | nil => constructor <;> intros <;> simp [F,liftRow]
    | cons r xs ih =>
      constructor
      · intro t ht
        simpa only [List.map_cons,List.sum_cons,liftRow,mul_add,add_zero] using
          congrArg₂ (· + ·) ((r.encoded L v x).support t ht) (ih.support t ht)
      · intro t ht
        change (((r.poly L v x + F xs).coeff (L-t)) : ℚ) = _
        rw [coeff_add,Nat.cast_add,(r.encoded L v x).repr t ht,ih.repr t ht]
        simp only [liftRow,List.map_cons,List.sum_cons,mul_add]
  have ev (xs : List FourthMenu) (z : ℕ) :
      (F xs).eval z = (xs.map fun r => r.value L z v x).sum := by
    induction xs with
    | nil => simp [F]
    | cons r xs ih =>
      change (r.poly L v x + F xs).eval z = _
      rw [eval_add,eval_poly,ih,List.map_cons,List.sum_cons]
  unfold digit run cost at *
  rw [← ev] at guard ⊢
  have h := (rep (active v x rs)).read guard 0 (Nat.zero_le _)
  simpa only [unitAt,liftRow,Nat.sub_zero,Nat.factorial_zero,Nat.cast_one,one_mul,
    ← mul_assoc,← mul_pow,show (256:ℚ)*2=512 by norm_num] using h

#print axioms read
end FourthMenu
end
end Uniform2754.CarrierDerivative
