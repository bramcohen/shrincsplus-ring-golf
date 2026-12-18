import Alias29HeaderNumeric
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
namespace Alias29.Header.Price
noncomputable section
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 30000

def base (q t : ℕ) := (2:ℝ)^((t:ℝ)/(1024*weight q 6))
theorem ge (q t : ℕ) : 1 ≤ base q t :=
  Real.one_le_rpow (by norm_num) (by positivity)

theorem ceilNat {x y : ℕ} (hy : 0 < y) : x ≤ divUp x y * y := by
  have h := Nat.mod_add_div (x+y-1) y
  have h1 := Nat.mod_lt (x+y-1) hy
  unfold divUp
  rw [Nat.mul_comm]
  omega

theorem ceilReal {x y : ℕ} (hy : 0 < y) : (x:ℝ)/y ≤ divUp x y := by
  rw [div_le_iff₀ (by exact_mod_cast hy : (0:ℝ)<y)]
  exact_mod_cast ceilNat (x:=x) hy

def root : ℝ := 2^((1:ℝ)/256)
theorem rootest : (lo:ℝ)/R ≤ root ∧ root ≤ (hi:ℝ)/R := by
  have hr : (0:ℝ)<R := by unfold R; positivity
  have he : root^256 = 2 := by
    rw [root,← Real.rpow_mul_natCast (by norm_num)]
    norm_num
  have hn : 0 < root := by unfold root; positivity
  have h₁ := root_checked.1.le
  have h₂ := root_checked.2.le
  constructor
  · rw [← pow_le_pow_iff_left₀ (by positivity) hn.le (by decide : 256 ≠ 0),he,div_pow,
      div_le_iff₀ (by positivity)]
    exact_mod_cast h₁
  · rw [← pow_le_pow_iff_left₀ hn.le (by positivity) (by decide : 256 ≠ 0),he,div_pow,
      le_div_iff₀ (by positivity)]
    exact_mod_cast h₂

def grid (i : ℕ) : ℝ := 2^((i:ℝ)/256)
theorem grid_split (i : ℕ) : grid i = root^(i%256) * 2^(i/256) := by
  have e : (i:ℝ) = (↑(i%256):ℝ) + 256*↑(i/256) := by exact_mod_cast (Nat.mod_add_div i 256).symm
  rw [grid,root,← Real.rpow_mul_natCast (by norm_num), ←Real.rpow_natCast (2:ℝ) (i/256),
    ← Real.rpow_add (by norm_num)]
  congr 1
  linarith

theorem grid_upper (i : ℕ) : grid i ≤ (powUp i:ℝ)/R := by
  have hr : (0:ℝ)<R := by unfold R; positivity
  have h : 0 < R^(i%256) := Nat.pow_pos (by decide)
  have u := ceilReal (x:=hi^(i%256)*R*2^(i/256)) h
  push_cast at u
  rw [grid_split,le_div_iff₀ hr]
  refine le_trans ?_ u
  rw [mul_right_comm, mul_div_right_comm]
  have hn : 0 < root := by unfold root; positivity
  have e := pow_le_pow_left₀ hn.le rootest.2 (i%256)
  rw [div_pow] at e
  convert mul_le_mul_of_nonneg_right e (by positivity : (0:ℝ) ≤ R*2^(i/256)) using 1 <;> ring

theorem exp_upper {q : ℕ} (hq : 0 < weight q 6) (t v : ℕ) :
    base q t ^ v ≤ (expU q t v:ℝ)/R := by
  refine le_trans ?_ (grid_upper _)
  rw [base,grid,← Real.rpow_mul_natCast (by norm_num)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have h := ceilReal (x:=t*v) (y:=4*weight q 6) (by omega)
  push_cast at h
  rw [div_mul_eq_mul_div]
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right h (by norm_num : (0:ℝ) ≤ 256))
  ring
theorem lower {q : ℕ} (hq : 0 < weight q 6) (t v : ℕ) :
    let s := t*v/(4*weight q 6)
    (lo/R:ℝ)^(s%256) * 2^(s/256) ≤ base q t^v := by
  intro s
  have hr : (0:ℝ)<R := by unfold R; positivity
  have hl : (0:ℝ)<lo := by unfold lo; positivity
  refine le_trans (b:=grid s) ?_ ?_
  · rw [grid_split]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) rootest.1 _) (by positivity)
  rw [base,grid,← Real.rpow_mul_natCast (by norm_num)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have hh := Nat.div_mul_le_self (t*v) (4*weight q 6)
  have he : (s:ℝ)*(4*weight q 6) ≤ t*(v:ℝ) := by exact_mod_cast hh
  have hn : (0:ℝ)<weight q 6 := by exact_mod_cast hq
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith

theorem price_upper {q u h e t : ℕ} (hq : 0 < weight q 6)
    (hs : h+e ≤ q) (hb : 32-2*h-e ≠ 0) :
    ((B q u (32-2*h-e) t:ℝ)/R)^(q-(h+e)) / base q t ^ target q h e ≤
    (price q u h e t:ℝ)/2^200 := by
  have hr : (0:ℝ)<R := by unfold R; positivity
  have hl : (0:ℝ)<lo := by unfold lo; positivity
  let S := t*target q h e/(4*weight q 6)
  let b := B q u (32-2*h-e) t
  let n := q-(h+e)
  have hu := ceilReal (x:=b^n*2^200*R^(S%256)) (y:=R^n*2^(S/256)*lo^(S%256))
      (by unfold R lo; positivity)
  have eq : price q u h e t = divUp (b^n*2^200*R^(S%256)) (R^n*2^(S/256)*lo^(S%256)) := by
    simp only [price,if_neg (not_lt.mpr hs),if_neg hb]
    rfl
  rw [eq,le_div_iff₀ (by positivity)]
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at hu
  refine le_trans ?_ hu
  have l := lower hq t (target q h e)
  change ((b:ℝ)/R)^n / base q t^target q h e * 2^200 ≤ _
  refine le_trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_left (by positivity) (by positivity) l) (by positivity)) ?_
  change ((b:ℝ)/R)^n / ((lo/R:ℝ)^(S%256) * 2^(S/256)) * 2^200 ≤ _
  rw [div_pow,div_pow]
  exact le_of_eq (by field_simp)

theorem avoid_upper (n u : ℕ) (h : 0 < u) :
    (((u-1:ℕ):ℝ)/u)^n ≤ (avoid n u:ℝ)/2^200 := by
  have hu := ceilReal (x:=(u-1)^n*2^200) (Nat.pow_pos (n:=n) h)
  rw [avoid,le_div_iff₀ (by positivity)]
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at hu
  rw [div_pow,div_mul_eq_mul_div]
  exact hu
end
end Alias29.Header.Price
