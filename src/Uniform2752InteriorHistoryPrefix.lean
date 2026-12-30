import Uniform2752InteriorBandRankRule

/-! Build a Rule from simultaneous local bounds at extendible prefixes.
No conditional probability and no rate on a dead prefix are required. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Labels
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace Replay
variable {ι Λ Ω : Type} [Fintype Λ] {S : Finset ι} {cost : ι → ℚ}
    {rank : ι → ℕ} {label : Ω → ι → Λ} {need : Ω → ι → ℚ}

def agrees (S : Finset ι) (rank : ι → ℕ) (y : ι) (f g : ι → Λ) :=
  ∀ z ∈ S, rank z < rank y → f z = g z

def Budget (S : Finset ι) (rank : ι → ℕ) (cost : ι → ℚ)
    (label : Ω → ι → Λ) (need : Ω → ι → ℚ) (y : ι) (f : ι → Λ) (w : Λ → ℚ) :=
  (∀ l, 0 ≤ w l) ∧ StepBound w (cost y) ∧
    ∀ x, agrees S rank y f (label x) → need x y ≤ w (label x y)

/-- The continuation type Ω can be empty, even at a valid configuration. -/
def Live (S : Finset ι) (rank : ι → ℕ) (cost : ι → ℚ)
    (label : Ω → ι → Λ) (need : Ω → ι → ℚ) :=
  ∀ y ∈ S, ∀ f, (∃ x, agrees S rank y f (label x)) →
    ∃ w, Budget S rank cost label need y f w

def mask (S : Finset ι) (rank : ι → ℕ) (fallback : Λ) (y : ι) (f : ι → Λ) :=
  fun z => if z ∈ S ∧ rank z < rank y then f z else fallback

theorem build (fallback : Λ) (inj : Set.InjOn rank S) (pos : ∀ y ∈ S, 0 ≤ cost y)
    (live : Live S rank cost label need) :
    ∃ r : Rule S cost Λ, ∀ x y, y ∈ S → need x y ≤ r.rate y (label x) (label x y) := by
  have all : ∀ y, ∀ f : ι → Λ, ∃ w : Λ → ℚ,
      y ∈ S → Budget S rank cost label need y f w := by
    intro y f
    by_cases hy : y ∈ S
    · by_cases ext : ∃ x, agrees S rank y f (label x)
      · obtain ⟨w,hw⟩ := live y hy f ext
        exact ⟨w,fun _ => hw⟩
      exact ⟨fun _ => 0,fun _ => ⟨fun _ => le_rfl,
        Or.inl ⟨fallback,pos y hy,fun _ _ => rfl⟩,
        fun x hx => (ext ⟨x,hx⟩).elim⟩⟩
    exact ⟨fun _ => 0,fun h => (hy h).elim⟩
  choose w hw using all
  let cut := mask S rank fallback
  refine ⟨⟨rank,inj,fun y f => w y (cut y f),?_,
    fun y hy f => (hw y (cut y f) hy).1,pos,
    fun y hy f => (hw y (cut y f) hy).2.1⟩,?_⟩
  · intro y _ f g same
    apply congrArg (w y)
    funext z
    unfold cut mask
    split
    · rename_i hz
      exact same z hz.1 hz.2
    · rfl
  · intro x y hy
    apply (hw y (cut y (label x)) hy).2.2 x
    intro z hz earlier
    simp [cut,mask,hz,earlier]

theorem forced {y : ι} {f : ι → Λ} (l : Λ) (one : cost y = 1)
    (same : ∀ x, agrees S rank y f (label x) → label x y = l)
    (unit : ∀ x, agrees S rank y f (label x) → need x y ≤ 1) :
    ∃ w, Budget S rank cost label need y f w := by
  refine ⟨fun a => if a = l then 1 else 0,?_,Or.inl ⟨l,?_,?_⟩,?_⟩
  · intro a; split <;> norm_num
  · simp [one]
  · intro a ha; exact if_neg ha
  · intro x hx; simpa [same x hx] using unit x hx

#print axioms build
#print axioms forced
end Replay
end
end Short2755.Primary.RootGame.Alias29.Contacts.Labels
