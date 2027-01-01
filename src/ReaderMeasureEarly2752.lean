import ReaderMeasureSpace2752

/-! Normalize the early decorated draw without sampling the secret column.
ReaderMeasureSpace2752, keeping the same leaves. -/
namespace Uniform2752.Reader.Prep.Measure
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 17000

theorem block_total {Y : Type} [Fintype Y] [DecidableEq Y] [Nonempty Y] (b : Block Y) :
    ∑ z, b.wt z = 1 := by
  have h := congrArg (fun g : Y → ℚ => ∑ y, g y) (funext b.fibre)
  dsimp only at h
  rw [sum_comm] at h
  have hy : (Fintype.card Y : ℚ) ≠ 0 := by positivity
  simpa [hy] using h

variable {A U : Type} [Fintype A] [Nonempty A] [DecidableEq U] (f : A → U)

theorem layout_total : ∑ a, Root.prior f (a,()) = 1 := by
  have hl : (Root.layouts f : ℚ) ≠ 0 := by
    have hp : 0 < Root.layouts f := card_pos.mpr (univ_nonempty.image f)
    positivity
  rw [← Equiv.sum_comp (Root.split f).symm,Fintype.sum_sigma]
  have inner (u : Root.Layout f) :
      (∑ x : Root.Raw f u, Root.prior f (x.val,())) = 1 / (Root.layouts f : ℚ) := by
    obtain ⟨a,_,ha⟩ := mem_image.mp u.property
    have hn : Nonempty (Root.Raw f u) := ⟨⟨a,ha⟩⟩
    have hp : (Fintype.card (Root.Raw f u) : ℚ) ≠ 0 := by positivity
    have count (x : Root.Raw f u) : Root.fibre f x.val = Fintype.card (Root.Raw f u) := by
      rw [Root.fibre,x.property,Fintype.card_subtype]
    simp only [Root.prior,count,Fintype.card_unit,Nat.cast_one,mul_one,
      sum_const,card_univ,nsmul_eq_mul]
    rw [div_mul_eq_div_div,mul_div_cancel₀ _ hp]
  change (∑ u : Root.Layout f, ∑ x : Root.Raw f u, Root.prior f (x.val,())) = _
  simp_rw [inner]
  rw [sum_const,card_univ,nsmul_eq_mul,Fintype.card_coe]
  change (Root.layouts f : ℚ) * (1 / Root.layouts f) = 1
  exact mul_div_cancel₀ _ hl

variable {Y : Type} [Fintype Y] [DecidableEq Y] [Nonempty Y]
    (coin : Draw) (tree : A × Unit → coin.I → Block Y)

theorem root_total : ∑ z, Root.weight f coin tree z = 1 := by
  rw [Fintype.sum_sigma,Fintype.sum_prod_type]
  simp only [Fintype.sum_unique,Fintype.sum_sigma,Root.weight,← mul_sum,
    block_total,mul_one,Draw.total]
  exact layout_total f

def earlyDraw : Draw where
  I := Root.Leaf coin tree
  wt := Root.weight f coin tree
  pos := Root.positive f coin tree
  total := root_total f coin tree

#print axioms block_total
#print axioms layout_total
#print axioms root_total
end
end Uniform2752.Reader.Prep.Measure
