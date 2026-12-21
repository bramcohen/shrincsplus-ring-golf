import Uniform2754OrderedAligned
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Ordered
open Contacts Paired Finset
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000

def reuse (k : ℕ) := 1 / (2:ℚ)^(min 11 k)

theorem atAge {d k : ℕ} (h : k ≤ d) (e : d ≤ 44) : siteRate d ≤ reuse k := by
  have c : ∀ i : Fin 45, ceiling (2^i.val) * 2^(min 11 i.val) ≤ 2^i.val := by
    decide +kernel
  rw [siteRate,reuse,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  have z : ceiling (2^d) * 2^(min 11 k) ≤ 2^d :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 2)
      (min_le_min_left 11 h))).trans (c ⟨d,by omega⟩)
  exact_mod_cast z

variable {X : Type} {p : X → Path} {T : Finset X} {d t k : ℕ} {M : ℚ} {z y : Site}

theorem laterSite (old : Sparse p blank T d M) (same : ∀ v ∈ T, (p v).site d = z)
    (late : d+k ≤ t) (last : t ≤ 44) (hits : ∀ v ∈ T, (p v).site t = y) :
    Sparse p blank T t (M * reuse k) := by
  apply sparseMono p (pin old (Subset.refl _) (by omega) last same hits) (Subset.refl _)
  exact mul_le_mul_of_nonneg_left (atAge (by omega) (by omega)) (sparseNonneg p old)

theorem fixedChild (old : Sparse p blank T d M) (same : ∀ v ∈ T, (p v).site d = z)
    (last : d+1 ≤ 44) (child : ∀ v ∈ T, (p v).site (d+1) = y) :
    Sparse p blank T (d+1) (M / 2) := by
  have h := laterSite old same (k:=1) le_rfl last child
  rw [reuse,show min 11 1 = 1 by decide,pow_one,←mul_div_assoc,mul_one] at h
  exact h

#print axioms fixedChild
#print axioms laterSite
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Ordered
