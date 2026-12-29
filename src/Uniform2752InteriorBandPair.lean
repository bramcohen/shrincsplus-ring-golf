import Uniform2752InteriorBandChoices

/-! Partition by the destinations served by remaining donors. Retain
injectivity for those donors when enlarging the direct choices. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.RootElim.Model
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {ι ρ : Type} [Fintype ι] [Fintype ρ] [LinearOrder ρ]
  {M : Model ι ρ} {H : ρ → ℚ} {P : ι → ℚ} {v : ρ} {I : Finset ρ}

variable {a d : ι → ℚ} {m K D W : Finset ι} {g : ι → Option ι}

def keep (W : Finset ι) (g : ι → Option ι) (y : ι) := if y ∈ W then g y else none

def remaining (K D : Finset ι) (g : ι → Option ι) :=
  K.filter fun y => ∀ x, g y = some x → x ∉ D

def injections (m W : Finset ι) := univ.filter (Fixed m W)

theorem Fixed.decompose (hg : Fixed m K g) (e : remaining K D g = W) :
    (keep W g,keep (K \ W) g) ∈ injections (m \ D) W ×ˢ choices (m ∩ D) (K \ W) := by
  subst W
  rw [mem_product, injections, mem_filter, choices, Fintype.mem_piFinset]
  refine ⟨⟨mem_univ _,?_,?_,?_⟩,?_⟩
  · intro y
    by_cases hy : y ∈ remaining K D g
    · simp [keep,hy,(hg.1 y).mpr (mem_filter.mp hy).1]
    simp [keep,hy]
  · intro y x ex
    dsimp only [keep] at ex
    split at ex
    · rename_i hy
      exact mem_sdiff.mpr ⟨hg.2.1 _ _ ex,(mem_filter.mp hy).2 x ex⟩
    contradiction
  · intro y z x ey ez
    dsimp only [keep] at ey ez
    split at ey <;> split at ez <;> first | contradiction | exact hg.2.2 _ _ _ ey ez
  · intro y
    dsimp only [options,keep]
    split
    · rename_i hy
      obtain ⟨hk,out⟩ := mem_sdiff.mp hy
      obtain ⟨x,ex⟩ := Option.ne_none_iff_exists'.mp ((hg.1 y).mpr hk)
      have xd : x ∈ D := by
        by_contra hn
        exact out (mem_filter.mpr ⟨hk,fun z ez => by
          rw [ex] at ez
          exact (Option.some_injective _ ez) ▸ hn⟩)
      exact mem_image.mpr ⟨x,mem_inter.mpr ⟨hg.2.1 _ _ ex,xd⟩,ex.symm⟩
    exact mem_singleton_self _

omit [Fintype ι] in
theorem Fixed.unique {g' : ι → Option ι} (hg : Fixed m K g) (hg' : Fixed m K g')
    (eq : (keep W g,keep (K \ W) g) = (keep W g',keep (K \ W) g')) : g = g' := by
  funext y
  by_cases hy : y ∈ K
  · by_cases hw : y ∈ W
    · simpa [keep,hw] using congrFun (Prod.mk.inj eq).1 y
    simpa [keep,hy,hw] using congrFun (Prod.mk.inj eq).2 y
  exact (not_ne_iff.mp (mt (hg.1 y).mp hy)).trans (not_ne_iff.mp (mt (hg'.1 y).mp hy)).symm

#print axioms Fixed.decompose
#print axioms Fixed.unique
end
end Short2755.Primary.RootGame.Alias29.Contacts.RootElim.Model
