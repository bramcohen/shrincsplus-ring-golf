import SignLogCapMomentSharedHTReached2752

/-! The reached shared HT stages have exactly two possible price rows. -/
namespace Alias29.U2752.LogCap.Price
set_option autoImplicit false

theorem shared_ht_stage_cases (s : Fin 3) (n : ℕ) (hn : n < s.val) :
    (⟨s.val - n, by have := s.isLt; omega⟩ : Fin 4) = 1 ∨
      (⟨s.val - n, by have := s.isLt; omega⟩ : Fin 4) = 2 := by
  have bound := s.isLt
  by_cases one : s.val - n = 1
  · left
    exact Fin.ext one
  · right
    apply Fin.ext
    omega

#print axioms shared_ht_stage_cases
end Alias29.U2752.LogCap.Price
