import Uniform2754CarrierSecondMenu

/-! At fixed diagonal exponent j, the two previous pools b,c leave
t=b+c-j units of demand. Group membership uses b+c before splitting.
The previous caps are packed along c, with one word per (i,x,b). -/
namespace Uniform2754.CarrierDerivative
open Finset Polynomial CarrierPacked
noncomputable section

structure ThirdMenu where
  menu : Checked
  group : ℕ
  weights : ℕ → ℕ
  codes : ℕ → ℕ → ℕ → ℕ

namespace ThirdMenu

def a (r : ThirdMenu) := r.menu.input.a

def prior (r : ThirdMenu) (i x b c : ℕ) :=
  field (r.codes i x b / 2^(20*c))

def splitSeed (r : ThirdMenu) (j x i t : ℕ) :=
  if r.group = demandGroup (j+t) then
    2^j * total (fun b => b.choose j * r.prior i x b (j+t-b)) (j+t+1)
  else 0

def seed (r : ThirdMenu) (L j x i t : ℕ) : ℚ :=
  if i+x+j+t ≤ L then r.splitSeed j x i t else 0

def coeffs (r : ThirdMenu) (L j x i : ℕ) :=
  reversed (fun t => if i+x+j+t ≤ L then
    r.splitSeed j x i t * t.factorial * 512^(L-t) else 0) (L+1)

theorem seed_enc (r : ThirdMenu) (L j x i : ℕ) :
    Enc L (polynomial (r.coeffs L j x i)) (liftRow L (r.seed L j x i)) := by
  constructor
  · intro t ht
    simp [liftRow,seed,show ¬i+x+j+t ≤ L by omega]
  · intro t ht
    rw [coeff_seed,coeffs,reversed_read _ _ _ ht,Option.getD_some,liftRow,seed]
    split
    · rw [unitAt,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
        show (512:ℚ) = 256*2 by norm_num,mul_pow]
      ac_rfl
    · simp

def poly (r : ThirdMenu) (L j d : ℕ) :=
  secondPoly r.a d r.weights r.menu.input.price (range 29)
    (fun x i => polynomial (r.coeffs L j x i))

def fee (r : ThirdMenu) (L j d : ℕ) :=
  secondRow r.a d r.weights r.menu.input.price (range 29) (r.seed L j)

theorem encoded (r : ThirdMenu) (L j d : ℕ) :
    Enc L (r.poly L j d) (liftRow L (r.fee L j d)) :=
  second_enc r.a d r.weights r.menu.input.price (range 29)
    (F:=fun x i => polynomial (r.coeffs L j x i)) (p:=r.seed L j)
    (fun x _ i _ t ht => by simp [seed,show ¬i+x+j+t ≤ L by omega])
    (fun x _ i _ => r.seed_enc L j x i)

def base (r : ThirdMenu) (L j B x : ℕ) :=
  total (fun i => r.weights i * (horner B (r.coeffs L j x i) * (B+1)^(r.a-i))) (r.a+1)

def value (r : ThirdMenu) (L j B d : ℕ) :=
  total (fun v => r.base L j B (d-v) * r.menu.run v (B*512)) (d+1)

theorem eval_poly (r : ThirdMenu) (L j B d : ℕ) :
    (r.poly L j d).eval B = r.value L j B d := by
  simp only [poly,secondPoly,rankPoly,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_seed,
    eval_add,eval_one,eval_X,value,base,total_eq,r.menu.valid]
  refine sum_congr rfl fun v _ => congrArg (_ * ·) (sum_congr rfl fun l _ => ?_)
  rw [mul_assoc,← mul_pow,show 2*(B*256)=B*512 by ring]

def run (L j B d : ℕ) (rs : List ThirdMenu) :=
  (rs.map fun r => r.value L j B d).sum

def cost (L j d y : ℕ) (rs : List ThirdMenu) :=
  (rs.map fun r => r.fee L j d y).sum

theorem read (L j B d y : ℕ) (rs : List ThirdMenu)
    (hy : y ≤ L) (guard : run L j 1 d rs < B) :
    ((run L j B d rs / B^(L-y) % B : ℕ) : ℚ) =
      unitAt L y * 2^(L-y) * cost L j d y rs := by
  let F := fun xs : List ThirdMenu => (xs.map fun r => r.poly L j d).sum
  have rep (xs : List ThirdMenu) : Enc L (F xs) (liftRow L (fun t => cost L j d t xs)) := by
    induction xs with
    | nil => constructor <;> intros <;> simp [F,cost,liftRow]
    | cons r xs ih =>
      constructor
      · intro t ht
        simpa only [cost,List.map_cons,List.sum_cons,liftRow,mul_add,add_zero] using
          congrArg₂ (· + ·) ((r.encoded L j d).support t ht) (ih.support t ht)
      · intro t ht
        change (((r.poly L j d + F xs).coeff (L-t)) : ℚ) = _
        rw [coeff_add,Nat.cast_add,(r.encoded L j d).repr t ht,ih.repr t ht]
        simp only [liftRow,cost,List.map_cons,List.sum_cons,mul_add]
  have ev (xs : List ThirdMenu) (z : ℕ) : (F xs).eval z = run L j z d xs := by
    induction xs with
    | nil => simp [F,run]
    | cons r xs ih =>
      change (r.poly L j d + F xs).eval z = _
      rw [eval_add,eval_poly,ih]
      rfl
  rw [← ev] at guard ⊢
  rw [(rep rs).read guard y hy,liftRow,mul_assoc]

#print axioms read
end ThirdMenu
end
end Uniform2754.CarrierDerivative
