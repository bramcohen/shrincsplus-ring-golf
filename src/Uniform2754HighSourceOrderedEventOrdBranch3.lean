import Uniform2754HighSourceOrderedEventOrdBranch2
/-!
Step 3, cumulative form (danieljperry-c1).  DRAFT, stub-checked (appended to OrdBranch, OrdBranch2; not built in the chain).
No `sorry`.  Additive, new names.

`Zcum w new n s H` : the state `H` is the set of ALL items so far; the new items of date `s + 1` are chosen inside `new s H`.
`Zcum_le` : if `new s H` is inside the seeds of date `s + 1` and the children `ch s v` (of date `s + 1`) of the items `v` of `H`,
and each item keeps a budget with `(1 + lam (s+1) v) * prod_{c in ch s v} (1 + w c (1 + lam (s+1) c)) <= 1 + lam s v`,
then `Zcum n s H <= Gbr Gamma n s * prod_{v in H} (1 + lam s v)`.
Use: children of an item several dates later (a family attached under a pin, a side branch from a visit on an orphan's path).
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset
open scoped Classical
noncomputable section

variable {ι : Type}

/-- Cumulative form: the state is the set `H` of all items so far; the new items of date `s + 1`
are chosen inside `new s H` and are added to the state. -/
def Zcum (w : ℕ → ι → ℚ) (new : ℕ → Finset ι → Finset ι) : ℕ → ℕ → Finset ι → ℚ
  | 0, _, _ => 1
  | n + 1, s, H => ∑ N ∈ (new s H).powerset, (∏ c ∈ N, w (s + 1) c) * Zcum w new n (s + 1) (H ∪ N)

/-- **Cumulative branching bound.**  Children of an item may appear at any later date: the item
`v` keeps a budget `lam s v` that pays, at each date, for its children of that date and for its
own remaining budget. -/
theorem Zcum_le (w : ℕ → ι → ℚ) (new : ℕ → Finset ι → Finset ι) (seeds : ℕ → Finset ι)
    (ch : ℕ → ι → Finset ι) (lam : ℕ → ι → ℚ) (Γ : ℕ → ℚ)
    (hw : ∀ s c, 0 ≤ w s c) (hl : ∀ s v, 0 ≤ lam s v)
    (hnew : ∀ s H, new s H ⊆ seeds (s + 1) ∪ H.biUnion (ch s))
    (hseed : ∀ s, ∏ c ∈ seeds (s + 1), (1 + w (s + 1) c * (1 + lam (s + 1) c)) ≤ Γ s)
    (hsup : ∀ s v, (1 + lam (s + 1) v) * ∏ c ∈ ch s v, (1 + w (s + 1) c * (1 + lam (s + 1) c)) ≤
      1 + lam s v) :
    ∀ n s H, Zcum w new n s H ≤ Gbr Γ n s * ∏ v ∈ H, (1 + lam s v) := by
  have hΓ : ∀ s, 0 ≤ Γ s := fun s =>
    le_trans (Finset.prod_nonneg fun c _ => by
      have := mul_nonneg (hw (s + 1) c) (by linarith [hl (s + 1) c] : (0 : ℚ) ≤ 1 + lam (s + 1) c)
      linarith) (hseed s)
  intro n
  induction n with
  | zero =>
    intro s H
    simp only [Zcum, Gbr, one_mul]
    exact one_le_prodQ _ (fun v => by linarith [hl s v]) H
  | succ n ih =>
    intro s H
    simp only [Zcum, Gbr]
    set e : ι → ℚ := fun v => 1 + lam (s + 1) v with he
    set f : ι → ℚ := fun c => 1 + w (s + 1) c * (1 + lam (s + 1) c) with hf
    have he1 : ∀ v, 1 ≤ e v := fun v => by simp only [he]; linarith [hl (s + 1) v]
    have hf1 : ∀ c, 1 ≤ f c := fun c => by
      have := mul_nonneg (hw (s + 1) c) (by linarith [hl (s + 1) c] : (0 : ℚ) ≤ 1 + lam (s + 1) c)
      simp only [hf]; linarith
    have hG := Gbr_nonneg Γ hΓ n (s + 1)
    have hepos : ∀ T : Finset ι, 0 ≤ ∏ v ∈ T, e v := fun T =>
      le_trans zero_le_one (one_le_prodQ e he1 T)
    have hfpos : ∀ T : Finset ι, 0 ≤ ∏ v ∈ T, f v := fun T =>
      le_trans zero_le_one (one_le_prodQ f hf1 T)
    have hun : ∀ A B : Finset ι, ∏ c ∈ A ∪ B, e c ≤ (∏ c ∈ A, e c) * ∏ c ∈ B, e c := by
      intro A B
      have h2 := Finset.prod_union_inter (s₁ := A) (s₂ := B) (f := e)
      have h3 := one_le_prodQ e he1 (A ∩ B)
      nlinarith [hepos (A ∪ B)]
    have hunf : ∀ A B : Finset ι, ∏ c ∈ A ∪ B, f c ≤ (∏ c ∈ A, f c) * ∏ c ∈ B, f c := by
      intro A B
      have h2 := Finset.prod_union_inter (s₁ := A) (s₂ := B) (f := f)
      have h3 := one_le_prodQ f hf1 (A ∩ B)
      nlinarith [hfpos (A ∪ B)]
    have h1 : ∀ N ∈ (new s H).powerset,
        (∏ c ∈ N, w (s + 1) c) * Zcum w new n (s + 1) (H ∪ N) ≤
          Gbr Γ n (s + 1) * (∏ v ∈ H, e v) * ∏ c ∈ N, w (s + 1) c * e c := by
      intro N _
      have hp : 0 ≤ ∏ c ∈ N, w (s + 1) c := Finset.prod_nonneg fun c _ => hw _ _
      calc (∏ c ∈ N, w (s + 1) c) * Zcum w new n (s + 1) (H ∪ N)
          ≤ (∏ c ∈ N, w (s + 1) c) * (Gbr Γ n (s + 1) * ((∏ v ∈ H, e v) * ∏ v ∈ N, e v)) :=
            mul_le_mul_of_nonneg_left
              (le_trans (ih _ _) (mul_le_mul_of_nonneg_left (hun H N) hG)) hp
        _ = _ := by rw [Finset.prod_mul_distrib]; ring
    have h3 : ∏ c ∈ new s H, f c ≤ (∏ c ∈ seeds (s + 1), f c) * ∏ v ∈ H, ∏ c ∈ ch s v, f c :=
      le_trans (prod_le_prod_subsetQ f hf1 (hnew s H))
        (le_trans (hunf _ _) (mul_le_mul_of_nonneg_left (prod_biUnion_le f hf1 (ch s) H) (hfpos _)))
    have h4 : (∏ v ∈ H, e v) * ∏ v ∈ H, ∏ c ∈ ch s v, f c ≤ ∏ v ∈ H, (1 + lam s v) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_le_prod
        (fun v _ => mul_nonneg (le_trans zero_le_one (he1 v)) (hfpos _)) fun v _ => hsup s v
    have h5 : 0 ≤ ∏ v ∈ H, ∏ c ∈ ch s v, f c := Finset.prod_nonneg fun v _ => hfpos _
    calc ∑ N ∈ (new s H).powerset, (∏ c ∈ N, w (s + 1) c) * Zcum w new n (s + 1) (H ∪ N)
        ≤ ∑ N ∈ (new s H).powerset,
            Gbr Γ n (s + 1) * (∏ v ∈ H, e v) * ∏ c ∈ N, w (s + 1) c * e c := Finset.sum_le_sum h1
      _ = Gbr Γ n (s + 1) * (∏ v ∈ H, e v) * ∏ c ∈ new s H, f c := by
          rw [← Finset.mul_sum]
          congr 1
          exact (Finset.prod_one_add (f := fun c => w (s + 1) c * e c) (new s H)).symm
      _ ≤ Gbr Γ n (s + 1) * (∏ v ∈ H, e v) *
            ((∏ c ∈ seeds (s + 1), f c) * ∏ v ∈ H, ∏ c ∈ ch s v, f c) :=
          mul_le_mul_of_nonneg_left h3 (mul_nonneg hG (hepos _))
      _ = Gbr Γ n (s + 1) * (∏ c ∈ seeds (s + 1), f c) *
            ((∏ v ∈ H, e v) * ∏ v ∈ H, ∏ c ∈ ch s v, f c) := by ring
      _ ≤ Gbr Γ n (s + 1) * Γ s * ∏ v ∈ H, (1 + lam s v) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hseed s) hG) h4
            (mul_nonneg (hepos _) h5) (mul_nonneg hG (hΓ s))
      _ = _ := by ring

#print axioms Zcum_le
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
