import Uniform2754IncompleteTerminalOrders
import Uniform2754IncompleteTerminalRowCover
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 2700
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
namespace AnyCut
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
namespace Terminal
variable {X Y : Type}

theorem multiplicity (s u : Finset (Fin n)) (A : Finset X) (T : Finset Y)
    (c : X → LabelOrder s → Y) (f : X → ℚ) (g : Y → ℚ)
    (nn : ∀ y ∈ T, 0 ≤ g y)
    (mem : ∀ x ∈ A, ∀ σ, c x σ ∈ T)
    (fee : ∀ x ∈ A, ∀ σ, f x = g (c x σ))
    (same : ∀ x ∈ A, ∀ z ∈ A, ∀ σ τ, c x σ = c z τ →
      patternOf s u σ = patternOf s u τ)
    (inj : ∀ x ∈ A, ∀ z ∈ A, ∀ σ, c x σ = c z σ → x = z) :
    (s.card.factorial : ℚ) * ∑ x ∈ A, f x ≤
      factor s.card (s ∩ u).card * ∑ y ∈ T, g y := by
  let D := A ×ˢ (univ : Finset (LabelOrder s))
  have eq : (s.card.factorial : ℚ) * ∑ x ∈ A, f x = ∑ d ∈ D, f d.1 := by
    simp only [D,sum_product,sum_const,card_univ,LabelOrder,Fintype.card_perm,
      Fintype.card_fin,nsmul_eq_mul,mul_sum]
  rw [eq,mul_sum]
  apply chargeCover D T _ _ (fun d y => c d.1 d.2 = y)
  · intro d hd
    have a := (mem_product.mp hd).1
    rw [fee _ a d.2]
    exact nn _ (mem _ a _)
  · exact fun d hd => ⟨_,mem _ (mem_product.mp hd).1 _,rfl⟩
  intro y hy V sub h
  have left (d) (hd : d ∈ V) := (mem_product.mp (sub hd)).1
  have le : V.card ≤ (s ∩ u).card.factorial * (s.card-(s ∩ u).card).factorial := by
    rcases V.eq_empty_or_nonempty with rfl | ⟨z,hz⟩
    · simp
    refine le_trans ?_ (patternBound s u z.2)
    apply card_le_card_of_injOn Prod.snd
    · intro d hd
      exact mem_filter.mpr ⟨mem_univ _,same _ (left d hd) _ (left z hz) _ _
        ((h d hd).trans (h z hz).symm)⟩
    rintro ⟨x,σ⟩ hx ⟨x',τ⟩ hx' e
    change σ = τ at e
    subst τ
    exact Prod.ext (inj x (left _ hx) x' (left _ hx') σ
      ((h _ hx).trans (h _ hx').symm)) rfl
  rw [sum_congr rfl (show ∀ d ∈ V, f d.1 = g y from
    fun d hd => (fee _ (left d hd) d.2).trans (congrArg g (h d hd))),
    sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (nn y hy)
  unfold factor
  exact_mod_cast le

#print axioms multiplicity
end Terminal
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
