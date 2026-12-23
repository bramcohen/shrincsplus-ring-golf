import Uniform2754LightMenuCache

/-! UNTESTED. Verify a contiguous interval of tags. Adjacent
intervals can be checked in separate reduction theorems. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Paired Reuse
noncomputable section
set_option maxHeartbeats 2400000
namespace FitMenu

def checkTags (tags : ℕ → ℕ) (price : Menu) (start len : ℕ) :=
  (List.range len).all fun i =>
    let n := start+i
    tags n == price (n/64) (4+n%64)

theorem checkTags_iff (tags : ℕ → ℕ) (price : Menu) (start len : ℕ) :
    checkTags tags price start len = true ↔
      ∀ n, start ≤ n → n < start+len → tags n = price (n/64) (4+n%64) := by
  simp only [checkTags, List.all_eq_true, List.mem_range, beq_iff_eq]
  constructor
  · intro h n hn he
    have z := h (n-start) (by omega)
    rwa [Nat.add_sub_of_le hn] at z
  · intro h i hi
    exact h (start+i) (by omega) (by omega)

theorem checkTags_join {tags : ℕ → ℕ} {price : Menu} {start a b : ℕ}
    (l : checkTags tags price start a = true)
    (r : checkTags tags price (start+a) b = true) :
    checkTags tags price start (a+b) = true := by
  rw [checkTags_iff] at l r ⊢
  intro n hn he
  by_cases h : n < start+a
  · exact l n hn h
  · exact r n (by omega) (by omega)

theorem checkTags_all {tags : ℕ → ℕ} {price : Menu}
    (ok : checkTags tags price 0 384 = true) :
    ∀ g < 6, ∀ t < 64, tags (64*g+t) = price g (4+t) := by
  rw [checkTags_iff] at ok
  intro g hg t ht
  have z := ok (64*g+t) (Nat.zero_le _) (by omega)
  rwa [show (64*g+t)/64=g by omega, show (64*g+t)%64=t by omega] at z

#print axioms checkTags_join
#print axioms checkTags_all
end FitMenu
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
