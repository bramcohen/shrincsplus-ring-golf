import Uniform2754HighSourceOrderedEventOrdPinFlow

/-! Group finite sets by the sum of the indices of their pins.
Discarding sets outside a downward closed family commutes with
convolution on the retained sets. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
namespace Bucket
variable {α : Type} [DecidableEq α]

structure Plan (α : Type) where
  sets : Finset (Finset α)
  down : ∀ {U V : Finset α}, U ∈ sets → V ⊆ U → V ∈ sets
  code : α → ℕ
  price : α → ℝ
  nonneg : ∀ x, 0 ≤ price x
  pos : ∀ x, 0 < code x

variable (p : Plan α) {f g : PinFlow α}

def group (n : ℕ) := p.sets.filter (fun U => ∑ i ∈ U, p.code i = n)

def weight (f : PinFlow α) (U : Finset α) := f.coeff U * ∏ i ∈ U, p.price i

def eval (f : PinFlow α) (n : ℕ) := ∑ U ∈ group p n, weight p f U

theorem weight_nn (hf : 0 ≤ f) (U : Finset α) : 0 ≤ weight p f U :=
  mul_nonneg (coeff_nonneg hf U) (prod_nonneg fun x _ => p.nonneg x)

theorem eval_nn (hf : 0 ≤ f) (n : ℕ) : 0 ≤ eval p f n :=
  sum_nonneg fun U _ => weight_nn p hf U

theorem eval_mul (hf : 0 ≤ f) (hg : 0 ≤ g) (n : ℕ) :
    eval p (f*g) n ≤ ∑ i ∈ range (n+1), eval p f i * eval p g (n-i) := by
  let S := (group p n).sigma (fun U => U.powerset)
  let T := (range (n+1)).sigma (fun i => group p i ×ˢ group p (n-i))
  let j : (Σ _ : Finset α, Finset α) → (Σ _ : ℕ, Finset α × Finset α) :=
    fun x => ⟨∑ i ∈ x.2, p.code i, x.2, x.1 \ x.2⟩
  let F : (Σ _ : ℕ, Finset α × Finset α) → ℝ :=
    fun x => weight p f x.2.1 * weight p g x.2.2
  have sub : S.image j ⊆ T := by
    intro x hx
    obtain ⟨⟨U,A⟩,h,rfl⟩ := mem_image.mp hx
    obtain ⟨hu,ha⟩ := mem_sigma.mp h
    obtain ⟨hs,hn⟩ := mem_filter.mp hu
    have hA : A ⊆ U := mem_powerset.mp ha
    have he := (sum_sdiff hA (f:=p.code)).trans hn
    refine mem_sigma.mpr ⟨mem_range.mpr ?_,mem_product.mpr ⟨?_,?_⟩⟩
    · dsimp [j]; omega
    · exact mem_filter.mpr ⟨p.down hs hA,rfl⟩
    · refine mem_filter.mpr ⟨p.down hs sdiff_subset,?_⟩
      dsimp [j]; omega
  have inj : Set.InjOn j S := by
    rintro ⟨U,A⟩ hu ⟨V,B⟩ hv he
    have e : A = B := congrArg (fun x => x.2.1) he
    subst B
    have e' : U \ A = V \ A := congrArg (fun x => x.2.2) he
    have hU : A ⊆ U := mem_powerset.mp (mem_sigma.mp hu).2
    have hV : A ⊆ V := mem_powerset.mp (mem_sigma.mp hv).2
    have : U = V := by rw [← sdiff_union_of_subset hU, e', sdiff_union_of_subset hV]
    subst V
    rfl
  calc
    _ = ∑ x ∈ S.image j, F x := by
      rw [sum_image inj]
      unfold S
      rw [sum_sigma]
      refine sum_congr rfl fun U _ => ?_
      rw [weight,mul_coeff,sum_mul]
      refine sum_congr rfl fun A ha => ?_
      dsimp [F,j,weight]
      rw [mul_mul_mul_comm (f.coeff A) (∏ i ∈ A, p.price i),mul_comm (∏ i ∈ A, p.price i),
        prod_sdiff (mem_powerset.mp ha)]
    _ ≤ ∑ x ∈ T, F x := sum_le_sum_of_subset_of_nonneg sub fun x _ _ =>
      mul_nonneg (weight_nn p hf _) (weight_nn p hg _)
    _ = _ := by
      unfold T
      rw [sum_sigma]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_product]
      simp only [eval,F,sum_mul,mul_sum]
      exact sum_comm

#print axioms eval_mul
end Bucket
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow
