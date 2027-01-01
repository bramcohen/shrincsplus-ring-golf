import HeavyGuardDirect2752

namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Direct
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

open _root_.Short2755.Primary.RootGame.Alias29.Geometry
variable {S : Finset Arc} {r : ℤ}

namespace Guard

theorem interior {i d n N : ℕ} (T : Finset (Fin N)) (eq : n = i+d+2)
    (lo : 3 ≤ i) (hi : i ≤ 8) (lag : d ≤ 9) (dest : Destination n r)
    (hit : ∀ j ∈ T, 0 < (j.val : ℤ) ∧ (j.val : ℤ) < size i ∧
      reaches (1024+j.val) (d+1) r) :
    (∑ _j ∈ T, ((2:ℚ)^(10-d)-1)) ≤ (2^(i+1)-1) * (interiorCap false n / 26) := by
  by_cases nine : n = 9
  · subst n
    obtain ⟨t,j,l,u,a,b,rfl⟩ := dest.2 rfl
    have empty : T = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro z hz
      obtain ⟨h,k,w⟩ := hit z hz
      exact early_guard_miss eq h k l u a b w
    simp [empty,interiorCap]
  by_cases ten : n = 10
  · subst n
    have h := guard_interior_sum T eq lo hit
    norm_num [interiorCap] at h ⊢
    exact h
  have hn := dest.1
  have a := Columns.ratio eq (by omega) hi lag
  have c : (T.card : ℚ) ≤ 2^(n-12) := by exact_mod_cast Columns.count T eq hit
  rw [sum_const,nsmul_eq_mul]
  apply (mul_le_mul c a (sub_nonneg.mpr (one_le_pow₀ (by norm_num))) (by positivity)).trans_eq
  simp only [interiorCap,Columns.rho,nine,ten,Bool.false_eq_true,if_false]
  ring

end Guard

#print axioms Guard.interior
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Direct
