import Uniform2754LateProductRatesRaw
import Uniform2754LateProductRun
import Uniform2754LateProductCache

namespace Uniform2754.LateProduct
open Short2755.Primary.RootGame.Alias29.Reentry
open Paired Paired.Forest.Single.Prefix
open Paired.Forest.Single.Prefix.Mixed
set_option maxHeartbeats 1000000

def Fraction.val (p : Fraction) : ℚ := (p.top:ℚ)/p.bot

theorem Fraction.nn (p : Fraction) : 0 ≤ p.val := by unfold val; positivity

theorem Fraction.mul_val (p q : Fraction) : (p.times q).val = p.val*q.val := by
  simp [val,times,div_mul_div_comm]

theorem Fraction.upper (p : Fraction) : p.val ≤ (p.up:ℚ)/2^224 := by
  by_cases h : p.bot = 0
  · simp [val,h]; positivity
  have le : (p.top:ℚ)*2^224 ≤ (p.up:ℚ)*p.bot := by
    exact_mod_cast ceiling_ge (p.top*2^224) p.bot (Nat.pos_of_ne_zero h)
  exact (div_le_div_iff₀ (by positivity : (0:ℚ) < p.bot) (by positivity)).mpr le

theorem Fraction.covers {p : Fraction} {a b : ℕ} {s : Slot}
    (v : s.ratio = p.val) (he : s.early ≤ (a:ℚ)/2048) (hl : s.late ≤ (b:ℚ)/2048) :
    Covers (p.line a b) s := by
  unfold Covers line
  dsimp only
  rw [v]
  refine ⟨p.upper,?_,?_⟩
  · refine le_trans ?_ (p.times ⟨a,2048⟩).upper
    rw [mul_val]
    exact mul_le_mul_of_nonneg_left (by simpa [val] using he) p.nn
  · refine le_trans ?_ (p.times ⟨b,2048⟩).upper
    rw [mul_val]
    exact mul_le_mul_of_nonneg_left (by simpa [val] using hl) p.nn

def Factors.val (f : Factors) : Ratios := ⟨f.x.val,f.y.val,f.z.val,f.py.val,f.pz.val⟩

theorem Factors.safe (f : Factors) : f.val.safe :=
  ⟨f.x.nn,f.y.nn,f.z.nn,f.py.nn,f.pz.nn⟩

theorem regularRatio (a d : Params) :
    (ordinaryFactors a d).val = ratio a.bank d.bank := by
  norm_num [ordinaryFactors,Factors.val,ratio,Params.bank,Fraction.val,
    div_div_div_cancel_right₀ (show (2:ℚ)^22 ≠ 0 by positivity),div_div_eq_mul_div]

theorem adequate (f : Factors) (u b : ℕ) (h : (factorsToRates f u b).plain.fits) :
    Adequate (factorsToRates f u b) f.val u b := by
  refine ⟨h,?_,?_,?_⟩
  · intro s hs
    rcases hs with rfl | rfl | rfl | rfl
    · refine ⟨f.x.line 0 0,.inr (.inl rfl),Fraction.covers rfl ?_ ?_⟩ <;> simp [idle]
    · refine ⟨f.y.line 0 1,.inr (.inr (.inl rfl)),Fraction.covers rfl ?_ ?_⟩ <;>
        norm_num [regular,makeSlot,Fine.quoteRate]
    · refine ⟨f.z.line 1 1,.inr (.inr (.inr rfl)),Fraction.covers rfl ?_ ?_⟩ <;>
        norm_num [regular,makeSlot,Fine.quoteRate]
    · refine ⟨_,.inl rfl,?_,?_,?_⟩
      · norm_num [factorsToRates,fresh]
      · simp only [fresh,one_mul]
        exact (freshRate u b).upper
      · simp only [fresh,one_mul]
        exact (freshRate u b).upper
  · intro t
    refine Fraction.covers (p:=f.y.times f.py) (a:=4) (b:=4) (f.y.mul_val f.py).symm ?_ ?_
    all_goals
      simp only [marked,makeSlot,Fine.quoteRate,budget]
      split_ifs <;> norm_num
  · intro t
    refine Fraction.covers (p:=f.z.times f.pz) (a:=4) (b:=1) (f.z.mul_val f.pz).symm ?_ ?_
    all_goals
      simp only [marked,makeSlot,Fine.quoteRate,budget]
      split_ifs <;> norm_num

#print axioms adequate
end Uniform2754.LateProduct

namespace Uniform2754.LateProduct
open Short2755.Primary.RootGame.Alias29.Reentry
open Paired Paired.Forest.Single.Prefix
open Paired.Forest.Single.Prefix.Mixed

def flag (t : ℕ) := if t=0 then 0 else 1

def finalPay (d : Bank) (w : Window) :=
  pay d (w.x+w.y+w.z) (flag w.tx) (flag w.ty) (flag w.tz)

theorem flag_le (t : ℕ) : flag t ≤ 1 := by unfold flag; split <;> omega

theorem flag_count {t z : ℕ} (h : z=0 → t=0) : flag t ≤ z := by
  unfold flag
  split <;> omega

theorem final_pos {d : Bank} (hd : d.valid) (w : Window) : 0 < finalPay d w := by
  obtain ⟨hx,_,_,hp,hq,hr⟩ := hd
  unfold finalPay pay
  positivity

theorem premium_flag (x : ℚ) (t : ℕ) : x^(flag t) = premium x t := by
  unfold flag premium
  split <;> simp

theorem final_eq (a : Params) (ha : a.bank.valid) (w : Window) :
    weight a.bank w * charge (finalFactors a).val w = finalPay a.bank w := by
  have eq : (finalFactors a).val =
      ⟨1,a.bank.X/a.bank.Y,a.bank.X/a.bank.Z,1,1⟩ := by
    simp [finalFactors,Factors.val,Fraction.val,Params.bank,
      div_div_div_cancel_right₀ (show (2:ℚ)^22 ≠ 0 by positivity)]
  have cancel (q : ℚ) (h : 0<q) (v : ℕ) :
      q^v * (a.bank.X/q)^v = a.bank.X^v := by
    rw [← mul_pow,mul_div_cancel₀ _ h.ne']
  have one (t : ℕ) : premium 1 t = 1 := by simp [premium]
  rw [eq]
  unfold weight charge finalPay pay
  simp only [one,one_pow,one_mul,mul_one,premium_flag,pow_add]
  calc
    _ = a.bank.X^w.x * (a.bank.Y^w.y * (a.bank.X/a.bank.Y)^w.y) *
        (a.bank.Z^w.z * (a.bank.X/a.bank.Z)^w.z) * premium a.bank.P w.tx *
        premium a.bank.Q w.ty * premium a.bank.R w.tz := by ring
    _ = _ := by
      rw [cancel _ ha.2.1,cancel _ (zero_lt_one.trans_le ha.2.2.1)]

theorem final_cap {n u c j : ℕ} {w : Window} {a : Params} (ha : a.bank.valid)
    (hw : Valid n w) (o : Bool) :
    (atProfile n u c j o (w.x+w.y+w.z) (flag w.tx) (flag w.ty) (flag w.tz) : ℚ) / 2^192 ≤
    (fastPeak n u c a j o : ℚ)/2^212 * finalPay a.bank w := by
  rw [fastPeak_eq]
  exact peak_upper o a ha (by have := hw.1; omega) (flag_le _) (flag_le _) (flag_le _)
    (Nat.add_le_add (Nat.add_le_add (flag_count hw.2.1) (flag_count hw.2.2.1))
      (flag_count hw.2.2.2))

#print axioms final_eq
#print axioms final_cap
end Uniform2754.LateProduct
