import Uniform2754ChainRepairGapExactReuse

/-! A discounted product bounds every term of the short-window reuse recurrence. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.SheetMass

theorem discountReuse {B : Spot → ℚ} {f : ℕ → ℚ} {p z c : ℚ}
    (nb : ∀ u, 0 ≤ B u) (np : 0 ≤ p) (nz : 0 ≤ z) (uz : z ≤ 1)
    (l : List Spot) (r : ℕ) (nc : 0 ≤ c) (cap : ∀ b ≤ r, f b ≤ c*p^(l.length+b)) :
    z^r * reuse B f l r ≤ c*p^r * (l.map fun u => p+z*B u).prod := by
  induction l generalizing c r with
  | nil =>
    simp only [reuse,List.length_nil,zero_add,List.map_nil,List.prod_nil,mul_one] at *
    exact (mul_le_mul_of_nonneg_left (cap r le_rfl) (pow_nonneg nz r)).trans
      (mul_le_of_le_one_left (mul_nonneg nc (pow_nonneg np r)) (pow_le_one₀ nz uz))
  | cons u l ih =>
    have next (b : ℕ) (hb : b ≤ r) : f b ≤ c*p*p^(l.length+b) := by
      rw [mul_assoc,← pow_succ',show l.length+b+1=(u::l).length+b by simp; omega]
      exact cap b hb
    have same := ih r (mul_nonneg nc np) next
    rw [reuse,List.map_cons,List.prod_cons,mul_add]
    cases r with
    | zero =>
      simp only [if_true,zero_mul,add_zero,pow_zero,one_mul,mul_one] at same ⊢
      refine same.trans ?_
      have hn : 0 ≤ (l.map fun u => p+z*B u).prod := by
        apply List.prod_nonneg
        intro x hx
        obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
        exact add_nonneg np (mul_nonneg nz (nb a))
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (mul_nonneg nz (nb u))) nc) hn
    | succ r =>
      have less := ih r (mul_nonneg nc np) (fun b hb => next b (Nat.le_succ_of_le hb))
      rw [if_neg (Nat.succ_ne_zero _)]
      have h := add_le_add same (mul_le_mul_of_nonneg_left less (mul_nonneg nz (nb u)))
      simp only [pow_succ,Nat.succ_sub_one] at h ⊢
      convert h using 1 <;> first | rfl | ring

#print axioms discountReuse
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.SheetMass
