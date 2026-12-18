import Alias29WeightedSelection
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.Repair
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 10000

variable {α β γ : Type}
def Pays (p : α → Prop) (f : α → ℚ) : Prop :=
  ∃ S : Finset α, (∀ i ∈ S, p i ∧ 0 ≤ f i) ∧ 1 ≤ ∑ i ∈ S,f i

theorem single {p : α → Prop} {f : α → ℚ} (i : α) (h : p i) (e : f i = 1) :
    Pays p f := by
  refine ⟨{i},?_,by simp [e]⟩
  simpa [e] using h

theorem combine [DecidableEq β] {p : β → Prop} {f : β → ℚ} {r : α → Prop} {g : α → ℚ}
    {t : α → γ → Prop} {u : α → γ → ℚ}
    (a : Pays r g) (b : ∀ i,r i → Pays (t i) (u i))
    (join : α → γ → β) (inj : Function.Injective (fun x : Σ _ : α,γ => join x.1 x.2))
    (valid : ∀ i j,r i → t i j → p (join i j) ∧ f (join i j)=g i * u i j) :
    Pays p f := by
  obtain ⟨S,h,l⟩ := a
  choose! T m k using fun i hi => b i (h i hi).1
  let F := fun x : Σ _ : α,γ => join x.1 x.2
  refine ⟨(S.sigma T).image F,?_,?_⟩
  · intro x hx
    obtain ⟨⟨i,j⟩,b,rfl⟩ := mem_image.mp hx
    obtain ⟨hi,hj⟩ := mem_sigma.mp b
    obtain ⟨hp,he⟩ := valid i j (h i hi).1 (m i hi j hj).1
    exact ⟨hp,he.symm ▸ mul_nonneg (h i hi).2 (m i hi j hj).2⟩
  rw [sum_image inj.injOn,sum_sigma]
  refine l.trans (sum_le_sum ?_)
  intro i hi
  calc
    g i ≤ g i * ∑ j ∈ T i,u i j := le_mul_of_one_le_right (h i hi).2 (k i hi)
    _ = _ := by
      rw [mul_sum]
      exact sum_congr rfl fun j hj => (valid i j (h i hi).1 (m i hi j hj).1).2.symm

#print axioms combine
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.Repair

