import Uniform2752InteriorBandAgeSum

/-! Assigning a separate rank within each letter turns each word
of fixed multiplicity into a family of distinct bijections. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Ref
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {n : ℕ} {α : Type} [Fintype α] [DecidableEq α]

theorem word_count (F : Finset (Fin n → α)) (m : α → ℕ)
    (counts : ∀ g ∈ F, ∀ a, Fintype.card {i // g i = a} = m a) :
    F.card ≤ n.factorial / ∏ a, (m a).factorial := by
  let U := Σ a, Fin (m a)
  let V := ∀ a, Equiv.Perm (Fin (m a))
  have pos : 0 < ∏ a, (m a).factorial := prod_pos fun a _ => Nat.factorial_pos _
  rcases F.eq_empty_or_nonempty with h|⟨g,hg⟩
  · simp [h]
  let e (f : F) : Fin n ≃ U := (Equiv.sigmaFiberEquiv f.val).symm.trans
    (Equiv.sigmaCongrRight fun a => Fintype.equivFinOfCardEq (counts _ f.property a))
  let encode (x : F × V) : Fin n ≃ U :=
    (e x.1).trans (Equiv.sigmaCongrRight x.2)
  have inj : Function.Injective encode := by
    rintro ⟨f,u⟩ ⟨k,v⟩ eq
    have fk : f = k := Subtype.ext (funext fun i =>
      congrArg (fun b : Fin n ≃ U => (b i).1) eq)
    subst k
    have uv : u = v := by
      funext a
      apply Equiv.ext
      intro j
      obtain ⟨i,hi⟩ := (e f).surjective ⟨a,j⟩
      have h := DFunLike.congr_fun eq i
      change Equiv.sigmaCongrRight u (e f i) = Equiv.sigmaCongrRight v (e f i) at h
      rw [hi] at h
      exact eq_of_heq (Sigma.mk.inj h).2
    rw [uv]
  have bound := Fintype.card_le_of_injective encode inj
  have size : Fintype.card (Fin n ≃ U) = n.factorial := by
    rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl (Fin n)) (e ⟨g,hg⟩).symm)]
    exact Fintype.card_perm.trans (by rw [Fintype.card_fin])
  rw [Nat.le_div_iff_mul_le pos]
  rw [size,Fintype.card_prod,Fintype.card_coe] at bound
  simpa only [V,Fintype.card_pi,Fintype.card_perm,Fintype.card_fin] using bound

#print axioms word_count
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Ref
