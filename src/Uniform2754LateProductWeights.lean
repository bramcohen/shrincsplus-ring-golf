import Uniform2754LateProductGrid
import Uniform2754ChainPrefixProofShift

namespace Uniform2754.LateProduct
open Short2755.Primary.RootGame.Alias29.Reentry
open Paired Paired.Forest.Single.Prefix
open Paired.Forest.Single.Prefix.Mixed

structure Bank where
  X : ℚ
  Y : ℚ
  Z : ℚ
  P : ℚ
  Q : ℚ
  R : ℚ

def Bank.valid (a : Bank) :=
  0 < a.X ∧ 0 < a.Y ∧ 1 ≤ a.Z ∧ 0 < a.P ∧ 0 < a.Q ∧ 1 ≤ a.R

def weight (a : Bank) (w : Window) :=
  a.X^w.x * premium a.P w.tx * (a.Y^w.y * premium a.Q w.ty) *
    (a.Z^w.z * premium a.R w.tz)

def ratio (a d : Bank) : Ratios :=
  ⟨d.Y/a.X,d.Z/a.Y,1/a.Z,d.R/a.Q,1/a.R⟩

def carry (d : Bank) (w : Window) :=
  d.Y^w.x * premium d.Q w.tx * (d.Z^w.y * premium d.R w.ty)

theorem premium_pos {p : ℚ} (hp : 0 < p) (t : ℕ) : 0 < premium p t := by
  unfold premium
  split <;> positivity

theorem weight_pos {a : Bank} (ha : a.valid) (w : Window) : 0 < weight a w := by
  obtain ⟨hx,hy,hz,hp,hq,hr⟩ := ha
  have := premium_pos hp w.tx
  have := premium_pos hq w.ty
  have := premium_pos (zero_lt_one.trans_le hr) w.tz
  unfold weight
  positivity


theorem ratio_safe {a d : Bank} (ha : a.valid) (hd : d.valid) : (ratio a d).safe := by
  obtain ⟨_,hy,hz,_,_,hr⟩ := hd
  obtain ⟨hx,hy',hz',_,hq,hr'⟩ := ha
  unfold Ratios.safe ratio
  dsimp
  exact ⟨by positivity,by positivity,by positivity,by positivity,by positivity⟩

theorem premium_cancel {p : ℚ} (hp : 0 < p) (q : ℚ) (t : ℕ) :
    premium p t * premium (q/p) t = premium q t := by
  unfold premium
  split
  · exact one_mul _
  exact mul_div_cancel₀ _ hp.ne'

theorem charge_eq {a d : Bank} (ha : a.valid) (link : a.P=d.Q) (w : Window) :
    weight a w * charge (ratio a d) w = carry d w := by
  obtain ⟨hx,hy,hz,_,hq,hr⟩ := ha
  have cancel (p q : ℚ) (hp : 0<p) (i : ℕ) :
      p^i * (q/p)^i = q^i := by rw [← mul_pow,mul_div_cancel₀ _ hp.ne']
  unfold weight charge ratio carry
  dsimp only
  rw [link]
  calc
    _ = (a.X^w.x * (d.Y/a.X)^w.x) * premium d.Q w.tx *
        ((a.Y^w.y * (d.Z/a.Y)^w.y) * (premium a.Q w.ty * premium (d.R/a.Q) w.ty)) *
        ((a.Z^w.z * (1/a.Z)^w.z) * (premium a.R w.tz * premium (1/a.R) w.tz)) := by ring
    _ = _ := by
      rw [cancel _ _ hx,cancel _ _ hy,cancel _ _ (zero_lt_one.trans_le hz),
        premium_cancel hq,premium_cancel (zero_lt_one.trans_le hr)]
      simp [premium]

def Valid (n : ℕ) (w : Window) :=
  w.k+w.x+w.y+w.z ≤ n ∧ (w.x=0 → w.tx=0) ∧ Legal w

theorem valid_move {n j s t : ℕ} {w : Window} (h : Valid n w)
    (hj : j+w.x ≤ n) (hs : s ≤ j) (ht : t ≠ 0 → s < j) :
    Valid n (move w n j s t) := by
  unfold Valid Legal move
  dsimp
  exact ⟨by omega,by omega,h.2.1,fun e => if_pos e⟩

theorem weight_move {d : Bank} (hd : d.valid) (n j s t : ℕ) (w : Window) :
    weight d (move w n j s t) ≤ d.X^(j-s) * premium d.P t * carry d w := by
  obtain ⟨hx,hy,hz,hp,hq,hr⟩ := hd
  have := premium_pos hp t
  have := premium_pos hq w.tx
  unfold weight move carry
  dsimp only
  rw [← mul_assoc _ _ (d.Z^w.y * premium d.R w.ty)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply mul_le_mul (pow_le_pow_right₀ hz (min_le_left _ _)) _ _ (by positivity)
  · split
    · simp only [premium,if_true]
      split <;> first | exact le_rfl | exact hr
    · exact le_rfl
  · exact (premium_pos (zero_lt_one.trans_le hr) _).le

#print axioms weight_move
end Uniform2754.LateProduct
