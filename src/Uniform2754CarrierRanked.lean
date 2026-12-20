import Uniform2754CarrierOffset

/-! Mix the rank entries and direct returns in Lean before applying each menu. -/
namespace Uniform2754.CarrierDerivative
open Polynomial Finset
noncomputable section

structure Ranked where
  menu : Checked
  weights : ℕ → ℕ
  seeds : ℕ → List ℕ

namespace Ranked

def a (r : Ranked) := r.menu.input.a

def base (r : Ranked) (x : ℕ) :=
  total (fun i => r.weights i * (horner x (r.seeds i) * (x+1)^(r.a-i))) (r.a+1)

def value (r : Ranked) (x v : ℕ) := r.base x * r.menu.run v (x*256)

def poly (r : Ranked) (v : ℕ) :=
  rankPoly r.a r.weights (fun i => polynomial (r.seeds i)) *
    ∑ l ∈ range 29, C (r.menu.input.price v l) * (X * C 256)^l

def fee (r : Ranked) (H v y : ℕ) :=
  ∑ l ∈ range 29, (r.menu.input.price v l : ℚ) *
    diff l (mix (1/256) r.a (fun i => r.weights i) (fun i => unscale H (r.seeds i))) y

theorem encoded (r : Ranked) (H v : ℕ) : Enc H (r.poly v) (r.fee H v) :=
  (rank_enc r.a r.weights (F:=fun i => polynomial (r.seeds i))
    (f:=fun i => unscale H (r.seeds i)) fun i _ => encode_seed H (r.seeds i)).slots
    (range 29) (r.menu.input.price v)

theorem eval_poly (r : Ranked) (x v : ℕ) : (r.poly v).eval x = r.value x v := by
  simp only [poly,rankPoly,eval_mul,eval_finsetSum,eval_C,eval_seed,eval_pow,eval_add,eval_X,
    eval_one,value,base,total_eq,r.menu.valid]

def run (x v : ℕ) : List Ranked → ℕ
  | [] => 0
  | r::rs => r.value x v + run x v rs

def series (v : ℕ) : List Ranked → ℕ[X]
  | [] => 0
  | r::rs => r.poly v + series v rs

def cost (H v y : ℕ) : List Ranked → ℚ
  | [] => 0
  | r::rs => r.fee H v y + cost H v y rs

theorem eval_series (x v : ℕ) (rs : List Ranked) : (series v rs).eval x = run x v rs := by
  induction rs with
  | nil => simp [series,run]
  | cons r rs ih => rw [series,run,eval_add,eval_poly,ih]

theorem repr (H v : ℕ) (rs : List Ranked) :
    Enc H (series v rs) (fun y => cost H v y rs) := by
  induction rs with
  | nil => constructor <;> intros <;> simp [series,cost]
  | cons r rs ih =>
    constructor
    · intro y hy
      rw [cost,(r.encoded H v).support y hy,ih.support y hy,zero_add]
    · intro y hy
      rw [series,coeff_add,Nat.cast_add,(r.encoded H v).repr y hy,ih.repr y hy,cost,mul_add]

theorem bound {H B b q : ℕ} (rs : List Ranked) (hb : b ≤ H)
    (cap : ∀ v, v ≤ b → run 1 v rs < B)
    (paid : readAt H B (fun v => run B v rs) b ≤ q) :
    (H.factorial : ℚ) * 256^H * (∑ v ∈ range (b+1), cost H v (b-v) rs) ≤ q := by
  rw [← readAt_eq (F:=fun v => series v rs) (f:=fun v y => cost H v y rs) hb
    (fun v _ => repr H v rs) (fun v hv => by rw [eval_series]; exact cap v (by simpa using hv))]
  simp only [eval_series]
  exact_mod_cast paid

#print axioms bound
end Ranked
end
end Uniform2754.CarrierDerivative
