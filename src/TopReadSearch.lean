import TopReadRate
import Uniform2752AnswerBits
import KeygenSearchCharge

/-! Honest root reads in a finite table of 256-bit answers. The two
ordered lists can depend on the view outside the reserved low fields.
The child price is a separate hypothesis, indexed by both demands. -/

namespace Uniform2752.Top.RootRead
open Finset BigOperators ShrincsGolfCandidate.Match
open scoped Classical
noncomputable section
set_option autoImplicit false

abbrev Slot := Fin size ⊕ Fin size

variable {X : Type} (p : Pool X)

/-- Reduce each selected low field to its 19-bit root label. -/
def labels (loc : Slot ↪ Fin p.count) (f : Fin p.count → p.Low) : Lists :=
  (fun i => residue (by decide) (f (loc (.inl i))),
   fun i => residue (by decide) (f (loc (.inr i))))

theorem labels_uniform (loc : Slot ↪ Fin p.count) (F : Lists → ℝ) :
    (𝔼 f, F (labels p loc f)) = 𝔼 l, F l := by
  let _ : NeZero modulus := ⟨by decide⟩
  let pieces : p.Low ≃ Fin (2^(p.width-19)) × Fin modulus :=
    (finCongr (by
      change 2^p.width = 2^(p.width-19) * 2^19
      rw [← pow_add, Nat.sub_add_cancel ((by decide : 19 ≤ 119).trans p.wide)])).trans
      finProdFinEquiv.symm
  let both : (Slot → Fin modulus) ≃ Lists := Equiv.sumArrowEquivProdArrow _ _ _
  have h := ex_pull Prod.snd (balanced (2^(p.width-19)) modulus) loc loc.injective
    (fun f => F (both f))
  rw [← ex_equiv ((Equiv.refl (Fin p.count)).arrowCongr pieces)] at h
  exact h.trans (ex_equiv both F)

variable (loc : p.View → Slot ↪ Fin p.count)

def count (g : X → BitVec 256) := used (labels p (loc (p.view g)) (p.low g))

variable [Fintype X]

/-- Even when the addresses depend on the view, the root read count
has the uniform list law on each fiber of that view. -/
theorem fresh (G : p.View → ℕ → ℝ) :
    (𝔼 g, G (p.view g) (count p loc g)) = 𝔼 l : Lists, 𝔼 v, G v (used l) := by
  have h := ex_equiv p.split (fun a => G a.1 (used (labels p (loc a.1) a.2)))
  simp only [Pool.split_apply] at h
  refine h.trans ?_
  rw [ex_prod]
  conv_rhs => rw [expect_comm]
  exact expect_congr rfl fun v _ => labels_uniform p (loc v) (fun l => G v (used l))

theorem root_moment : (𝔼 g, z ^ count p loc g) ≤ z ^ 1293 := by
  have h := fresh p loc (fun _ s => z^s)
  simp only [Fintype.expect_const] at h
  exact h.trans_le per_entry

/-- A sufficient test at the numerator from the 14,108 scenario.
The root charges one block per read. The caller bounds the combined
child moment for each requested pair of lengths and compares the
actual good-draw charge. No conditioning on root success is used. -/
theorem good_price (good : (X → BitVec 256) → Prop) (early : (X → BitVec 256) → ℕ)
    (ready : p.View → Prop) (child : p.View → ℕ → ℕ → ℕ)
    (pay : ∀ g, good g → ready (p.view g) ∧
      let s := count p loc g
      early g ≤ s + child (p.view g) ((s+1)/2) (s/2))
    (children : ∀ s ≤ 2*size, (𝔼 v, if ready v then z ^ child v ((s+1)/2) (s/2) else 0) ≤
      z ^ (11510+s)) :
    lazyPrice good early ≤ (target:ℝ)/2^64 := by
  let G (v : p.View) (s : ℕ) := z^s * if ready v then z ^ child v ((s+1)/2) (s/2) else 0
  have hz := zero_le_one.trans one_le
  rw [← show (scale:ℝ) = 2^64 by norm_num [scale]]
  refine le_trans ?_ ((fresh p loc G).trans_le (le_trans ?_ with_premium))
  · unfold lazyPrice
    refine ex_le_ex fun g => ?_
    by_cases h : good g
    · obtain ⟨ok,le⟩ := pay g h
      unfold G
      rw [if_pos h, if_pos ok, ← pow_add]
      exact pow_le_pow_right₀ one_le le
    · rw [if_neg h]
      unfold G
      refine mul_nonneg (pow_nonneg hz _) ?_
      split
      · exact pow_nonneg hz _
      · exact le_rfl
  · refine ex_le_ex fun l => ?_
    unfold G
    rw [← mul_expect, pow_add]
    exact mul_le_mul_of_nonneg_left (children _ (bounded l)) (pow_nonneg hz _)

#print axioms labels_uniform
#print axioms fresh
#print axioms root_moment
#print axioms good_price
end
end Uniform2752.Top.RootRead
