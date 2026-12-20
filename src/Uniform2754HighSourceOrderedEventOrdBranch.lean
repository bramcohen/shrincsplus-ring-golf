import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
/-!
Step 3 of the pins-only plan: the abstract branching sum (danieljperry-c1).  DRAFT, checked standalone (not built in the chain).
No `sorry`.  Additive, new names.  Mathlib only.

Items of a finite type `ι` live on dates.  A configuration is one set of items per date; the items of date `s + 1` are
chosen inside `avail s S`, which is contained in the seeds of date `s + 1` and the children `ch s v` of the items `v ∈ S`
of date `s`.  `Zbr w avail n s S` is the total weight of the continuations of `S` over `n` further dates.
`Zbr_le` : if `lam` is a supersolution, `prod_{c ∈ ch s v} (1 + w (s+1) c * (1 + lam (s+1))) <= 1 + lam s`, then
`Zbr n s S <= Cbr n s * (1 + lam s)^|S|`, with `Cbr` the product of the seed factors `1 + w c * (1 + lam)`.
`Zbr_empty_le` : from the empty slice, `Zbr n s ∅ <= Cbr n s`.
Intended use: items = pins (or pairs), children = attached births and free pairs charged to their least pinned parent,
`sum_{c ∈ ch s v} w c <= d`; seeds = independent births, total weight `x0`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset
open scoped Classical
noncomputable section

variable {ι : Type}

/-- The total weight of the continuations of the slice `S` of date `s` over `n` further dates. -/
def Zbr (w : ℕ → ι → ℚ) (avail : ℕ → Finset ι → Finset ι) : ℕ → ℕ → Finset ι → ℚ
  | 0, _, _ => 1
  | n + 1, s, S => ∑ S' ∈ (avail s S).powerset, (∏ c ∈ S', w (s + 1) c) * Zbr w avail n (s + 1) S'

/-- The seed constant. -/
def Cbr (w : ℕ → ι → ℚ) (seeds : ℕ → Finset ι) (lam : ℕ → ℚ) : ℕ → ℕ → ℚ
  | 0, _ => 1
  | n + 1, s => (∏ c ∈ seeds (s + 1), (1 + w (s + 1) c * (1 + lam (s + 1)))) * Cbr w seeds lam n (s + 1)

theorem Cbr_nonneg (w : ℕ → ι → ℚ) (seeds : ℕ → Finset ι) (lam : ℕ → ℚ) (hw : ∀ s c, 0 ≤ w s c)
    (hl : ∀ s, 0 ≤ lam s) : ∀ n s, 0 ≤ Cbr w seeds lam n s := by
  intro n
  induction n with
  | zero => intro s; simp [Cbr]
  | succ n ih =>
    intro s
    simp only [Cbr]
    refine mul_nonneg (Finset.prod_nonneg fun c _ => ?_) (ih _)
    have := mul_nonneg (hw (s + 1) c) (by linarith [hl (s + 1)] : (0 : ℚ) ≤ 1 + lam (s + 1))
    linarith

theorem one_le_prodQ (f : ι → ℚ) (hf : ∀ c, 1 ≤ f c) (T : Finset ι) : 1 ≤ ∏ c ∈ T, f c := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert a T ha ih =>
    rw [Finset.prod_insert ha]
    nlinarith [hf a]

theorem prod_le_prod_subsetQ (f : ι → ℚ) (hf : ∀ c, 1 ≤ f c) {A B : Finset ι} (h : A ⊆ B) :
    ∏ c ∈ A, f c ≤ ∏ c ∈ B, f c := by
  rw [← Finset.prod_sdiff h]
  nlinarith [one_le_prodQ f hf (B \ A), one_le_prodQ f hf A]

theorem prod_biUnion_le {κ : Type} (f : ι → ℚ) (hf : ∀ c, 1 ≤ f c) (g : κ → Finset ι) (S : Finset κ) :
    ∏ c ∈ S.biUnion g, f c ≤ ∏ v ∈ S, ∏ c ∈ g v, f c := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert v S hv ih =>
    rw [Finset.biUnion_insert, Finset.prod_insert hv]
    have h0 : ∀ T : Finset ι, 1 ≤ ∏ c ∈ T, f c := one_le_prodQ f hf
    have h1 : ∏ c ∈ g v ∪ S.biUnion g, f c ≤ (∏ c ∈ g v, f c) * ∏ c ∈ S.biUnion g, f c := by
      have h2 := Finset.prod_union_inter (s₁ := g v) (s₂ := S.biUnion g) (f := f)
      have h3 := h0 (g v ∩ S.biUnion g)
      have h4 : 0 ≤ ∏ c ∈ g v ∪ S.biUnion g, f c := le_trans zero_le_one (h0 _)
      nlinarith
    exact le_trans h1 (mul_le_mul_of_nonneg_left ih (le_trans zero_le_one (h0 _)))

theorem Zbr_le (w : ℕ → ι → ℚ) (avail : ℕ → Finset ι → Finset ι) (seeds : ℕ → Finset ι)
    (ch : ℕ → ι → Finset ι) (lam : ℕ → ℚ) (hw : ∀ s c, 0 ≤ w s c) (hl : ∀ s, 0 ≤ lam s)
    (hav : ∀ s S, avail s S ⊆ seeds (s + 1) ∪ S.biUnion (ch s))
    (hsup : ∀ s v, ∏ c ∈ ch s v, (1 + w (s + 1) c * (1 + lam (s + 1))) ≤ 1 + lam s) :
    ∀ n s S, Zbr w avail n s S ≤ Cbr w seeds lam n s * (1 + lam s) ^ S.card := by
  intro n
  induction n with
  | zero =>
    intro s S
    simp only [Zbr, Cbr, one_mul]
    exact one_le_pow₀ (by linarith [hl s])
  | succ n ih =>
    intro s S
    simp only [Zbr, Cbr]
    set f : ι → ℚ := fun c => 1 + w (s + 1) c * (1 + lam (s + 1)) with hf
    have hf1 : ∀ c, 1 ≤ f c := fun c => by
      have := mul_nonneg (hw (s + 1) c) (by linarith [hl (s + 1)] : (0 : ℚ) ≤ 1 + lam (s + 1))
      simp only [hf]; linarith
    have hC := Cbr_nonneg w seeds lam hw hl n (s + 1)
    have h1 : ∀ S' ∈ (avail s S).powerset,
        (∏ c ∈ S', w (s + 1) c) * Zbr w avail n (s + 1) S' ≤
          Cbr w seeds lam n (s + 1) * ∏ c ∈ S', w (s + 1) c * (1 + lam (s + 1)) := by
      intro S' _
      have hp : 0 ≤ ∏ c ∈ S', w (s + 1) c := Finset.prod_nonneg fun c _ => hw _ _
      calc (∏ c ∈ S', w (s + 1) c) * Zbr w avail n (s + 1) S'
          ≤ (∏ c ∈ S', w (s + 1) c) * (Cbr w seeds lam n (s + 1) * (1 + lam (s + 1)) ^ S'.card) :=
            mul_le_mul_of_nonneg_left (ih _ _) hp
        _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const]; ring
    have h2 : ∑ S' ∈ (avail s S).powerset, ∏ c ∈ S', w (s + 1) c * (1 + lam (s + 1)) =
        ∏ c ∈ avail s S, f c := by
      simp only [hf]
      rw [Finset.prod_one_add]
    have h3 : ∏ c ∈ avail s S, f c ≤ (∏ c ∈ seeds (s + 1), f c) * (1 + lam s) ^ S.card := by
      have h0 : ∀ T : Finset ι, 1 ≤ ∏ c ∈ T, f c := one_le_prodQ f hf1
      have ha : ∏ c ∈ avail s S, f c ≤ ∏ c ∈ seeds (s + 1) ∪ S.biUnion (ch s), f c :=
        prod_le_prod_subsetQ f hf1 (hav s S)
      have hb : ∏ c ∈ seeds (s + 1) ∪ S.biUnion (ch s), f c ≤
          (∏ c ∈ seeds (s + 1), f c) * ∏ c ∈ S.biUnion (ch s), f c := by
        have h2 := Finset.prod_union_inter (s₁ := seeds (s + 1)) (s₂ := S.biUnion (ch s)) (f := f)
        have h3 := h0 (seeds (s + 1) ∩ S.biUnion (ch s))
        have h4 : 0 ≤ ∏ c ∈ seeds (s + 1) ∪ S.biUnion (ch s), f c := le_trans zero_le_one (h0 _)
        nlinarith
      have hc : ∏ c ∈ S.biUnion (ch s), f c ≤ (1 + lam s) ^ S.card := by
        refine le_trans (prod_biUnion_le f hf1 (ch s) S) ?_
        rw [← Finset.prod_const]
        exact Finset.prod_le_prod (fun v _ => le_trans zero_le_one (h0 _)) fun v _ => hsup s v
      exact le_trans ha (le_trans hb (mul_le_mul_of_nonneg_left hc (le_trans zero_le_one (h0 _))))
    calc ∑ S' ∈ (avail s S).powerset, (∏ c ∈ S', w (s + 1) c) * Zbr w avail n (s + 1) S'
        ≤ ∑ S' ∈ (avail s S).powerset,
            Cbr w seeds lam n (s + 1) * ∏ c ∈ S', w (s + 1) c * (1 + lam (s + 1)) :=
          Finset.sum_le_sum h1
      _ = Cbr w seeds lam n (s + 1) * ∏ c ∈ avail s S, f c := by rw [← Finset.mul_sum, h2]
      _ ≤ Cbr w seeds lam n (s + 1) * ((∏ c ∈ seeds (s + 1), f c) * (1 + lam s) ^ S.card) :=
          mul_le_mul_of_nonneg_left h3 hC
      _ = _ := by ring

theorem Zbr_empty_le (w : ℕ → ι → ℚ) (avail : ℕ → Finset ι → Finset ι) (seeds : ℕ → Finset ι)
    (ch : ℕ → ι → Finset ι) (lam : ℕ → ℚ) (hw : ∀ s c, 0 ≤ w s c) (hl : ∀ s, 0 ≤ lam s)
    (hav : ∀ s S, avail s S ⊆ seeds (s + 1) ∪ S.biUnion (ch s))
    (hsup : ∀ s v, ∏ c ∈ ch s v, (1 + w (s + 1) c * (1 + lam (s + 1))) ≤ 1 + lam s) (n s : ℕ) :
    Zbr w avail n s ∅ ≤ Cbr w seeds lam n s := by
  simpa using Zbr_le w avail seeds ch lam hw hl hav hsup n s ∅

#print axioms Zbr_empty_le
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
