import Alias29Pooled
namespace Short2755.Primary.RootGame.Alias29.Load
open Windows
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
def common (k j : ℕ) := (pooled k j:ℚ) / 2^200
def factor (r : ℚ) (i : ℕ) := if i < 28 then r else r*r
theorem arithmetic (p q a i : ℕ)
    (h : p * 2^40 * 1000000 ≤ q*a*(if i < 28 then 1000 else a)) :
    (p:ℚ)/2^160 ≤ factor ((a:ℚ)/1000) i * ((q:ℚ)/2^200) := by
  unfold factor
  split <;> rename_i hi
  · rw [if_pos hi] at h
    have t : (p:ℚ)*2^40*1000000 ≤ (q:ℚ)*a*1000 := by exact_mod_cast h
    linarith only [t]
  · rw [if_neg hi] at h
    have t : (p:ℚ)*2^40*1000000 ≤ (q:ℚ)*a*a := by exact_mod_cast h
    linarith only [t]
theorem normalized (w : Row) (r : ℚ) (h : (w,r) ∈ AllRows.rows) (t : Fin 3) (i : ℕ) (hi : i < 98) :
    bound w t (i+1) ≤ factor r i * common t (i+1) := by
  obtain ⟨a,rfl,ha⟩ := compatible w r h
  exact arithmetic _ _ a i (ha t t.isLt i hi)
def commonPrice (t : Fin 3) (j : Fin 28) : ℚ := npos t * common t (j.val+1)
theorem ordinary (w : Row) (r : ℚ) (h : (w,r) ∈ AllRows.rows) (t : Fin 3) (j : Fin 28) :
    price w t j ≤ r * commonPrice t j := by
  have u := normalized w r h t j.val (by omega)
  rw [factor,if_pos j.isLt] at u
  unfold commonPrice
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left u (Nat.cast_nonneg _)
theorem large (w : Row) (r : ℚ) (h : (w,r) ∈ AllRows.rows) (t : Fin 3) (j : ℕ)
    (lo : 29 ≤ j) (hi : j ≤ 98) : bound w t j ≤ r*r*common t j := by
  have u := normalized w r h t (j-1) (by omega)
  rw [factor,if_neg (by omega),Nat.sub_add_cancel (by omega)] at u
  exact u
#print axioms ordinary
#print axioms large
end
end Short2755.Primary.RootGame.Alias29.Load
