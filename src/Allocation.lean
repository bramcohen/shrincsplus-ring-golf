import Power
namespace Short2755.Primary.PathRepair
open Shared
set_option maxHeartbeats 2000000

def Supports (x a p : ℚ) : Prop :=
  ∀ t : ℚ, 0 ≤ t → t ≤ 1 → t*x - a*d .equal*t^2 ≤ p

theorem support (x : ℚ) : Supports x 1 (price x) := by
  intro t _ ht
  have hd := (repricing .equal).1
  unfold price clip
  rcases le_total x (2*d .equal) with h|h
  · rw [min_eq_left h]
    field_simp
    linarith only [sq_nonneg (x-2*d .equal*t)]
  · rw [min_eq_right h]
    field_simp
    have hh := mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr h)
    linarith only [hh, mul_nonneg hd.le (sq_nonneg (1-t))]

theorem Supports.add {x a p y b q : ℚ} (hx : Supports x a p) (hy : Supports y b q) :
    Supports (x+y) (a+b) (p+q) := by
  intro t hn ht
  linarith only [hx t hn ht,hy t hn ht]

theorem Supports.close {x p : ℚ} (hp : Supports x 1 p) (hx : 0 ≤ x) : price x ≤ p := by
  have hd := (repricing .equal).1
  have hc : 0 ≤ clip x := le_min hx (by positivity)
  have hc' : clip x ≤ 2*d .equal := min_le_right _ _
  have h := hp (clip x/(2*d .equal)) (by positivity) (by
    rw [div_le_iff₀ (by positivity), one_mul]
    exact hc')
  unfold price clip at *
  rcases le_total x (2*d .equal) with he|he
  · rw [min_eq_left he] at h ⊢
    field_simp at h ⊢
    linarith only [h]
  · rw [min_eq_right he] at h ⊢
    field_simp at h ⊢
    linarith only [h]

theorem base {x b : ℚ} (hb : 0 < b) (hb' : b ≤ 1) :
    Supports x b (price x / b) := by
  intro t hn ht
  rw [le_div_iff₀ hb]
  have h := support x (b*t) (by positivity) (mul_le_one₀ hb' hn ht)
  linarith only [h]

-- A witness mass y may use any upper score z. The factor y/z is already
-- present in the weighted histogram measure.
theorem witness {y z a : ℚ} (hy : 0 ≤ y) (h : y ≤ z) (hz : 0 < z) (ha : 0 < a) :
    Supports y a (y*(a*price (z/a))/z) := by
  intro t hn ht
  have hd := (repricing .equal).1
  rw [le_div_iff₀ hz]
  have hs := support (z/a) t hn ht
  field_simp at hs
  linarith only [mul_le_mul_of_nonneg_left hs hy,
    mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ a*d .equal*t^2 by positivity)]

structure Slice where
  mass : ℚ
  weight : ℚ
  bill : ℚ
  valid : Supports mass weight bill

theorem collect (l : List Slice) :
    Supports (l.map Slice.mass).sum (l.map Slice.weight).sum (l.map Slice.bill).sum := by
  induction l with
  | nil => simp [Supports]
  | cons r l ih => simpa using r.valid.add ih

theorem combined {x b : ℚ} (l : List Slice)
    (hb : 0 < b) (hb' : b ≤ 1) (hw : b + (l.map Slice.weight).sum = 1)
    (hx : 0 ≤ x + (l.map Slice.mass).sum) :
    price (x + (l.map Slice.mass).sum) ≤ price x / b + (l.map Slice.bill).sum := by
  have hs := (base (x:=x) hb hb').add (collect l)
  rw [hw] at hs
  exact hs.close hx

#print axioms combined
#print axioms Supports.close
#print axioms Supports.add
#print axioms base
#print axioms witness
end Short2755.Primary.PathRepair
