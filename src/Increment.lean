import Shares
namespace Short2755.Primary.Grid
open Shared PathRepair
set_option maxHeartbeats 4000000

def tail (a x : ℚ) := max (x-a) 0

theorem gap (a b x z : ℚ) (h : a ≤ b) (xz : x ≤ z) :
    tail a x ^2 - tail b x ^2 ≤ tail a z ^2 - tail b z ^2 := by
  have diff (w : ℚ) : tail a w - tail b w = min (b-a) (tail a w) := by
    unfold tail
    rcases le_total w b with e|e
    · rw [max_eq_right (by linarith : w-b ≤ 0), sub_zero, min_eq_right]
      exact max_le (by linarith) (by linarith)
    · rw [max_eq_left (by linarith : 0 ≤ w-a),max_eq_left (by linarith : 0 ≤ w-b),
        min_eq_left (by linarith : b-a ≤ w-a)]
      ring
  have mono (t : ℚ) : tail t x ≤ tail t z :=
    max_le_max (sub_le_sub_right xz t) le_rfl
  have nn (t w : ℚ) : 0 ≤ tail t w := le_max_right _ _
  rw [sq_sub_sq, sq_sub_sq, mul_comm, mul_comm (tail a z + tail b z),diff,diff]
  exact mul_le_mul (min_le_min le_rfl (mono a)) (add_le_add (mono a) (mono b))
    (add_nonneg (nn a x) (nn b x)) (le_min (sub_nonneg.mpr h) (nn a z))

theorem formula (x : ℚ) :
    4*d .equal * price x = x^2 - tail (2*d .equal) x ^2 := by
  have hd := (repricing .equal).1
  unfold price clip tail
  rcases le_total x (2*d .equal) with h|h
  · rw [min_eq_left h, max_eq_right (sub_nonpos.mpr h)]
    field_simp
    ring
  · rw [min_eq_right h, max_eq_left (sub_nonneg.mpr h)]
    field_simp
    ring

theorem scaled (x b : ℚ) (hb : 0 < b) :
    4*d .equal * (b^2 * price (x/b)) = x^2 - tail (2*d .equal*b) x ^2 := by
  have e : b * tail (2*d .equal) (x/b) = tail (2*d .equal*b) x := by
    unfold tail
    rw [mul_max_of_nonneg _ _ hb.le, mul_zero,mul_sub,mul_div_cancel₀ _ hb.ne',mul_comm b]
  rw [mul_left_comm,formula,←e,mul_pow]
  field_simp

theorem combine {x y b : ℚ} (hy : 0 ≤ y) (hb : 0 < b) (one : b ≤ 1) :
    b * price ((x+y)/b) ≤ b * price (x/b) + (price (x+y)-price x)/b := by
  have hd := (repricing .equal).1
  have p := gap (2*d .equal*b) (2*d .equal) x (x+y)
    (mul_le_of_le_one_right (by positivity) one) (by linarith)
  apply le_of_mul_le_mul_left _ (show 0 < 4*d .equal*b by positivity)
  rw [mul_add (4*d .equal*b), mul_assoc (4*d .equal) b, mul_assoc (4*d .equal) b,
      ← mul_assoc b b, ← mul_assoc b b, ← sq, scaled _ _ hb, scaled _ _ hb,
      mul_assoc (4*d .equal) b, mul_div_cancel₀ _ hb.ne',mul_sub, formula, formula]
  linarith only [p]


theorem adjusted {x b : ℚ} (hb : 0 < b) : Supports x b (b*price (x/b)) := by
  intro t hn ht
  have h := mul_le_mul_of_nonneg_left (support (x/b) t hn ht) hb.le
  rw [mul_sub, ← mul_assoc, mul_comm b t, mul_assoc t b, mul_div_cancel₀ _ hb.ne'] at h
  linarith only [h]

open Diagonal in
theorem perLoad {slot q : ℕ}
    (row : (slot = 25 ∧ 10 ≤ q ∧ q ≤ 27) ∨ (slot = 30 ∧ 15 ≤ q ∧ q ≤ 27))
    (l : List Slice) (weights : l.map Slice.weight = (shares slot q).2)
    {x y : ℚ} (hy : 0 ≤ y) (hx : 0 ≤ x+y + (l.map Slice.mass).sum) :
    let b := (shares slot q).1
    price (x+y + (l.map Slice.mass).sum) ≤
      b*price (x/b) + (price (x+y)-price x)/b + (l.map Slice.bill).sum := by
  have h : Diagonal.valid (shares slot q) := by
    rcases row with ⟨rfl,h1,h2⟩|⟨rfl,h1,h2⟩
    · have t := table.1 ⟨q-10, by omega⟩
      simpa only [Nat.add_sub_of_le h1] using t
    · have t := table.2 ⟨q-15, by omega⟩
      simpa only [Nat.add_sub_of_le h1] using t
  have hs := (adjusted (x:=x+y) h.1).add (collect l)
  rw [weights,h.2.2.2.2] at hs
  exact (hs.close hx).trans (add_le_add (combine hy h.1 h.2.1) le_rfl)
#print axioms combine
#print axioms perLoad
end Short2755.Primary.Grid
