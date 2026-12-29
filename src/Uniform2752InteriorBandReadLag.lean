import Uniform2752InteriorBandLagRows

/-! A live lag whose source block is enabled reads the shared
selection vector at that source. -/
namespace Uniform2752InteriorBandRates
set_option autoImplicit false

def enabled (b f t : ℕ) : Prop :=
  t / 4 < b → b - t / 4 ≤ 3 → f / 2 ^ (b - t / 4 - 1) % 2 ≠ 0

theorem incoming_lag (v : List (List ℕ)) (s b f : ℕ) (z : Bool) (n : ℕ)
    (lo : (if z then 9 else 10) ≤ n) (hi : n < 20) :
    (incoming v s b f z).getD (n-9) [] = lag v s b f n := by
  by_cases h : n = 9
  · subst n
    cases z
    · simp at lo
    rfl
  have big : 10 ≤ n := by split at lo <;> omega
  rw [show n-9 = (n-10)+1 by omega,incoming_at _ _ _ _ _ _ (by omega),
    show 10+(n-10) = n by omega]

theorem take_active {v : List (List ℕ)} {m b f t : ℕ} (ht : t < 36) (hm : t < m)
    (flag : enabled b f t) :
    take (v.take m) b f t = v.getD t zero10 := by
  have e : ¬(t / 4 < b ∧ b - t / 4 ≤ 3 ∧ f / 2 ^ (b - t / 4 - 1) % 2 = 0) :=
    fun h => flag h.1 h.2.1 h.2.2
  simp only [take,if_neg (show ¬ t > 35 by omega),if_neg e,List.getD,List.getElem?_take,if_pos hm]

theorem active_lag {v : List (List ℕ)} {s m b f t : ℕ} {z : Bool}
    (lo : (if z then 9 else 10) ≤ s-t) (hi : s-t < 20)
    (ht : t < 36) (hm : t < m) (flag : enabled b f t) :
    (incoming (v.take m) s b f z).getD (s-t-9) [] = v.getD t zero10 := by
  have le : t ≤ s := by split at lo <;> omega
  rw [incoming_lag _ _ _ _ _ _ lo hi,lag,if_neg (by omega),Nat.sub_sub_self le,
    take_active ht hm flag]

#print axioms active_lag
end Uniform2752InteriorBandRates
