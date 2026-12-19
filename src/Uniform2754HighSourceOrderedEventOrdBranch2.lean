import Uniform2754HighSourceOrderedEventOrdBranch
/-!
Step 3, two-parent form (danieljperry-c1).  DRAFT, stub-checked (appended to OrdBranch; not built in the chain).  No `sorry`.
Additive, new names.

`Zbr_le_pot`  : general potential bound: `Phi (s+1) S <= prod_{c in S} beta c` and
  `prod_{c in avail s S} (1 + w c * beta c) <= Gamma s * Phi s S` give `Zbr n s S <= Gbr Gamma n s * Phi s S`.
`Zbr_le_pair` : the pair potential `Phi S = (1+lam)^|S| * (1+mu)^(rc S)`; `rc S` counts related pairs in `S`, `rc S <= |S|`
  (related graph of degree at most two); available items = seeds, children `ch v` of single items, free items `fr k` of the
  sources `k in src S` (`|src S| <= rc S`: one source per related pair).  Conditions, with `beta = (1+lam)(1+mu)`:
  seeds `prod (1 + w beta) <= Gamma s`, children `prod (1 + w beta) <= 1 + lam`, free `prod (1 + w beta) <= 1 + mu`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset
open scoped Classical
noncomputable section

variable {ι : Type}

/-- The constant of the general potential bound. -/
def Gbr (Γ : ℕ → ℚ) : ℕ → ℕ → ℚ
  | 0, _ => 1
  | n + 1, s => Γ s * Gbr Γ n (s + 1)

theorem Gbr_nonneg (Γ : ℕ → ℚ) (hΓ : ∀ s, 0 ≤ Γ s) : ∀ n s, 0 ≤ Gbr Γ n s := by
  intro n
  induction n with
  | zero => intro s; simp [Gbr]
  | succ n ih => intro s; simp only [Gbr]; exact mul_nonneg (hΓ s) (ih _)

/-- **General potential bound.**  `Φ` is dominated on the next slice by a product of per-item
factors `β`, and the available items satisfy the supersolution inequality. -/
theorem Zbr_le_pot (w : ℕ → ι → ℚ) (avail : ℕ → Finset ι → Finset ι) (Φ : ℕ → Finset ι → ℚ)
    (β : ℕ → ι → ℚ) (Γ : ℕ → ℚ) (hw : ∀ s c, 0 ≤ w s c) (hΓ : ∀ s, 0 ≤ Γ s)
    (hΦ1 : ∀ s S, 1 ≤ Φ s S)
    (hΦβ : ∀ s S, Φ (s + 1) S ≤ ∏ c ∈ S, β (s + 1) c)
    (hsup : ∀ s S, ∏ c ∈ avail s S, (1 + w (s + 1) c * β (s + 1) c) ≤ Γ s * Φ s S) :
    ∀ n s S, Zbr w avail n s S ≤ Gbr Γ n s * Φ s S := by
  intro n
  induction n with
  | zero =>
    intro s S
    simp only [Zbr, Gbr, one_mul]
    exact hΦ1 s S
  | succ n ih =>
    intro s S
    simp only [Zbr, Gbr]
    have hG := Gbr_nonneg Γ hΓ n (s + 1)
    have h1 : ∀ S' ∈ (avail s S).powerset,
        (∏ c ∈ S', w (s + 1) c) * Zbr w avail n (s + 1) S' ≤
          Gbr Γ n (s + 1) * ∏ c ∈ S', w (s + 1) c * β (s + 1) c := by
      intro S' _
      have hp : 0 ≤ ∏ c ∈ S', w (s + 1) c := Finset.prod_nonneg fun c _ => hw _ _
      calc (∏ c ∈ S', w (s + 1) c) * Zbr w avail n (s + 1) S'
          ≤ (∏ c ∈ S', w (s + 1) c) * (Gbr Γ n (s + 1) * ∏ c ∈ S', β (s + 1) c) :=
            mul_le_mul_of_nonneg_left
              (le_trans (ih _ _) (mul_le_mul_of_nonneg_left (hΦβ s S') hG)) hp
        _ = _ := by rw [Finset.prod_mul_distrib]; ring
    calc ∑ S' ∈ (avail s S).powerset, (∏ c ∈ S', w (s + 1) c) * Zbr w avail n (s + 1) S'
        ≤ ∑ S' ∈ (avail s S).powerset,
            Gbr Γ n (s + 1) * ∏ c ∈ S', w (s + 1) c * β (s + 1) c := Finset.sum_le_sum h1
      _ = Gbr Γ n (s + 1) * ∏ c ∈ avail s S, (1 + w (s + 1) c * β (s + 1) c) := by
          rw [← Finset.mul_sum, Finset.prod_one_add]
      _ ≤ Gbr Γ n (s + 1) * (Γ s * Φ s S) := mul_le_mul_of_nonneg_left (hsup s S) hG
      _ = _ := by ring

/-- **Pair potential.**  `Φ S = (1 + lam)^|S| * (1 + mu)^(rc S)`, where `rc S` counts the related
pairs inside `S` and `rc S <= |S|` (the related graph has degree at most two).  The available
items are the seeds, the children `ch v` of single items, and the free items `fr k` of the
sources `k ∈ src S`, where the number of sources is at most `rc S`. -/
theorem Zbr_le_pair {κ : Type} (w : ℕ → ι → ℚ) (avail : ℕ → Finset ι → Finset ι)
    (seeds : ℕ → Finset ι) (ch : ℕ → ι → Finset ι) (src : ℕ → Finset ι → Finset κ)
    (fr : ℕ → κ → Finset ι) (rc : Finset ι → ℕ) (lam mu : ℚ) (Γ : ℕ → ℚ)
    (hw : ∀ s c, 0 ≤ w s c) (hl : 0 ≤ lam) (hm : 0 ≤ mu)
    (hrc : ∀ S, rc S ≤ S.card) (hsrc : ∀ s S, (src s S).card ≤ rc S)
    (hav : ∀ s S, avail s S ⊆ seeds (s + 1) ∪ (S.biUnion (ch s) ∪ (src s S).biUnion (fr s)))
    (hseed : ∀ s, ∏ c ∈ seeds (s + 1), (1 + w (s + 1) c * ((1 + lam) * (1 + mu))) ≤ Γ s)
    (hch : ∀ s v, ∏ c ∈ ch s v, (1 + w (s + 1) c * ((1 + lam) * (1 + mu))) ≤ 1 + lam)
    (hfr : ∀ s k, ∏ c ∈ fr s k, (1 + w (s + 1) c * ((1 + lam) * (1 + mu))) ≤ 1 + mu) :
    ∀ n s S, Zbr w avail n s S ≤ Gbr Γ n s * ((1 + lam) ^ S.card * (1 + mu) ^ rc S) := by
  have hβ0 : (0 : ℚ) ≤ (1 + lam) * (1 + mu) := by positivity
  have hl1 : (1 : ℚ) ≤ 1 + lam := by linarith
  have hm1 : (1 : ℚ) ≤ 1 + mu := by linarith
  have hΓ : ∀ s, 0 ≤ Γ s := fun s =>
    le_trans (Finset.prod_nonneg fun c _ => by
      have := mul_nonneg (hw (s + 1) c) hβ0
      linarith) (hseed s)
  refine Zbr_le_pot w avail (fun _ S => (1 + lam) ^ S.card * (1 + mu) ^ rc S)
    (fun _ _ => (1 + lam) * (1 + mu)) Γ hw hΓ ?_ ?_ ?_
  · intro s S
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hl1) (one_le_pow₀ hm1)
  · intro s S
    rw [Finset.prod_const, mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hm1 (hrc S)) (pow_nonneg (by linarith) _)
  · intro s S
    set f : ι → ℚ := fun c => 1 + w (s + 1) c * ((1 + lam) * (1 + mu)) with hf
    have hf1 : ∀ c, 1 ≤ f c := fun c => by
      have := mul_nonneg (hw (s + 1) c) hβ0
      simp only [hf]; linarith
    have h0 := one_le_prodQ f hf1
    have hun : ∀ A B : Finset ι, ∏ c ∈ A ∪ B, f c ≤ (∏ c ∈ A, f c) * ∏ c ∈ B, f c := by
      intro A B
      have h2 := Finset.prod_union_inter (s₁ := A) (s₂ := B) (f := f)
      have h3 := h0 (A ∩ B)
      have h4 : 0 ≤ ∏ c ∈ A ∪ B, f c := le_trans zero_le_one (h0 _)
      nlinarith
    have hA : ∏ c ∈ S.biUnion (ch s), f c ≤ (1 + lam) ^ S.card := by
      refine le_trans (prod_biUnion_le f hf1 (ch s) S) ?_
      rw [← Finset.prod_const]
      exact Finset.prod_le_prod (fun v _ => le_trans zero_le_one (h0 _)) fun v _ => hch s v
    have hB : ∏ c ∈ (src s S).biUnion (fr s), f c ≤ (1 + mu) ^ rc S := by
      refine le_trans (prod_biUnion_le f hf1 (fr s) (src s S)) ?_
      refine le_trans ?_ (pow_le_pow_right₀ hm1 (hsrc s S))
      rw [← Finset.prod_const]
      exact Finset.prod_le_prod (fun v _ => le_trans zero_le_one (h0 _)) fun k _ => hfr s k
    have hpos : ∀ T : Finset ι, 0 ≤ ∏ c ∈ T, f c := fun T => le_trans zero_le_one (h0 T)
    calc ∏ c ∈ avail s S, f c
        ≤ ∏ c ∈ seeds (s + 1) ∪ (S.biUnion (ch s) ∪ (src s S).biUnion (fr s)), f c :=
          prod_le_prod_subsetQ f hf1 (hav s S)
      _ ≤ (∏ c ∈ seeds (s + 1), f c) *
            ∏ c ∈ S.biUnion (ch s) ∪ (src s S).biUnion (fr s), f c := hun _ _
      _ ≤ (∏ c ∈ seeds (s + 1), f c) *
            ((∏ c ∈ S.biUnion (ch s), f c) * ∏ c ∈ (src s S).biUnion (fr s), f c) :=
          mul_le_mul_of_nonneg_left (hun _ _) (hpos _)
      _ ≤ Γ s * ((1 + lam) ^ S.card * (1 + mu) ^ rc S) :=
          mul_le_mul (hseed s) (mul_le_mul hA hB (hpos _) (pow_nonneg (by linarith) _))
            (mul_nonneg (hpos _) (hpos _)) (hΓ s)

#print axioms Zbr_le_pair
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
