import Uniform2754LateProductRateCacheData
import Uniform2754LateProductRateShare
import Uniform2754LateProductRateFixedRead
import Alias29ContactsInitial

namespace Uniform2754.LateProduct.Fast
open Short2755.Primary.RootGame.Alias29.Reentry
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
set_option exponentiation.threshold 1024

def FixedMatrices : Prop :=
  ∀ {u b e l t : ℕ} {i o : Bool},
    ((u=64 ∧ b=0 ∧ i=false ∧ e+l=0) ∨
     ((u=16 ∨ u=32 ∨ u=64) ∧ b=1 ∧ i=false) ∨ (u=64 ∧ b=2)) →
    e+l ≤ 28 → t < 3 → cache u b e l i o t = fixedRate u b e l i o t

theorem cache_read_of_matrices (checked : FixedMatrices)
    {u b k e l t s : ℕ} {i o : Bool}
    (hu : Width u) (hb : b < 8) (h : k+e+l ≤ 28) (ht : t < 3) (hs : s ≤ k+e+l)
    (used : b=0 → i=false ∧ e+l=0) :
    Raw.readRate (cache u b e l i o t) k s = K u b k e l i o t s := by
  have he : e+l ≤ 28 := by omega
  by_cases h0 : b=0
  · subst b
    obtain ⟨rfl,hz⟩ := used rfl
    have ce : cache u 0 e l false o t = cache 64 0 e l false o t := rfl
    rw [ce,checked (Or.inl ⟨rfl,rfl,rfl,hz⟩) he ht,
      fixed_read hb h ht hs,K,K,top_rates u]
  by_cases h1 : b=1
  · subst b
    cases i
    · rw [checked (Or.inr (Or.inl ⟨hu,rfl,rfl⟩)) he ht]
      exact fixed_read hb h ht hs
    simp [cache,source,K,second_zero,Raw.readRate]
  have ce : cache u b e l i o t = cache 64 2 e l i o t := by
    simp [cache,source,h0,h1]
  rw [ce,checked (Or.inr (Or.inr ⟨rfl,rfl⟩)) he ht,
    fixed_read (by decide : 2 < 8) h ht hs,K,K,middle_rates u b e l i o t (by omega) hb]

#print axioms cache_read_of_matrices
end Uniform2754.LateProduct.Fast
