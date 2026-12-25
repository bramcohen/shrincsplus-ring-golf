import Uniform2753Wire
namespace Uniform2753.Wire
open Alt131 Alt131.Wire Uniform2753.Bridge
set_option maxRecDepth 8000
set_option maxHeartbeats 1500000

theorem ceil_bound (x y : ℕ) (hy : 0 < y) : x ≤ ceilDiv x y * y := by
  have h := Nat.mod_lt (x+y-1) hy
  have k := Nat.mod_add_div (x+y-1) y
  rw [Nat.mul_comm y] at k
  unfold ceilDiv
  omega

def restoreDigit (bound m q r : ℕ) : Option ℕ :=
  if r < m ∧ q*m+r < bound then some (q*m+r) else none

theorem restored {bound m q r x : ℕ} (hm : 0 < m) :
    restoreDigit bound m q r = some x ↔ x < bound ∧ x/m = q ∧ x%m = r := by
  constructor
  · unfold restoreDigit
    split
    · rename_i h
      intro e
      cases e
      rw [Nat.mul_comm q m,Nat.add_comm (m*q),Nat.add_mul_div_left _ _ hm,
        Nat.div_eq_of_lt h.1,zero_add,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h.1]
      exact ⟨by simpa [add_comm,mul_comm] using h.2,rfl,rfl⟩
    · simp
  · rintro ⟨hx,rfl,rfl⟩
    unfold restoreDigit
    rw [Nat.mul_comm,Nat.add_comm,Nat.mod_add_div]
    exact if_pos ⟨Nat.mod_lt _ hm,hx⟩

def width (i : Fin 4) : ℕ := if i.val = 0 ∨ i.val = 3 then 120 else 119
theorem leaf (i : Fin 4) {x : ℕ} (hx : x < 131*2^(width i)) :
    x/newCT i.val < carry i.val (width i) ∧
    restoreDigit (131*2^(width i)) (newCT i.val) (x/newCT i.val) (x%newCT i.val) = some x := by
  have pos : 0 < newCT i.val := by fin_cases i <;> decide
  exact ⟨(Nat.div_lt_iff_lt_mul pos).mpr (hx.trans_le (ceil_bound _ _ pos)),
    (restored pos).mpr ⟨hx,rfl,rfl⟩⟩

theorem path {x y m : ℕ} (hm : 0 < m) (hx : x < 131*2^120) (e : x%m = y%m) :
    x/m < nodeRad m ∧ restoreDigit (131*2^120) m (x/m) (y%m) = some x := by
  refine ⟨(Nat.div_lt_iff_lt_mul hm).mpr (hx.trans_le ?_), (restored hm).mpr ⟨hx,rfl,e⟩⟩
  rw [nodeRad,mul_right_comm]
  exact Nat.mul_le_mul_right (2^104) (ceil_bound (131*2^16) m hm)

theorem top {s y u x : ℕ} (ok : checkedJoin s y u = some x) :
    u/98791 < ceilDiv (131*2^101) (5*98791) ∧
    u%98791 < 98791 ∧ x < 131*2^120 ∧ x%524288 = y%524288 := by
  obtain ⟨hx,eq,e,_⟩ := (Alias29.Wire.top_exact s y u x).mp ok
  have h : x < 131*2^120 := hx
  subst u
  refine ⟨?_,Nat.mod_lt _ (by decide),h,eq⟩
  unfold ceilDiv
  omega
#print axioms leaf
#print axioms path
#print axioms top
end Uniform2753.Wire
