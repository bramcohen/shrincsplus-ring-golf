import Uniform2754ChainRepairQuota
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
namespace MaxFee
variable {I J : Type} (code : I → J) (fee : I → ℚ)
def maximal (W M : Finset I) :=
  ∀ i∈W, ∃ m∈M, code m=code i ∧ fee i ≤ fee m

theorem prune (W : Finset I) : ∃ M : Finset I,M ⊆ W ∧ Set.InjOn code (M:Set I) ∧
    maximal code fee W M := by
  classical
  let _ : DecidableEq I := Classical.typeDecidableEq _
  let _ : DecidableEq J := Classical.typeDecidableEq _
  let D := W.image code
  have get (d : ↥D) : ∃ i∈W, code i=d.val ∧ ∀ a∈W,code a=d.val → fee a ≤ fee i := by
    let T := W.filter fun i => code i=d.val
    obtain ⟨a,h,u⟩ := mem_image.mp d.property
    obtain ⟨i,j,m⟩ := exists_max_image T fee ⟨a,mem_filter.mpr ⟨h,u⟩⟩
    exact ⟨i,(mem_filter.mp j).1,(mem_filter.mp j).2,fun b v e =>
      m b (mem_filter.mpr ⟨v,e⟩)⟩
  choose f hit val best using get
  refine ⟨D.attach.image f,?_,?_,?_⟩
  · intro i h
    obtain ⟨d,_,rfl⟩ := mem_image.mp h
    exact hit d
  · intro i h j k same
    obtain ⟨d,_,rfl⟩ := mem_image.mp h
    obtain ⟨e,_,rfl⟩ := mem_image.mp k
    exact congrArg f (Subtype.ext ((val d).symm.trans (same.trans (val e))))
  intro i h
  let d : ↥D := ⟨code i, mem_image_of_mem code h⟩
  exact ⟨f d,mem_image_of_mem f (mem_attach _ d),val d,best d i h rfl⟩

theorem bill {W M A : Finset I} (good : maximal code fee W M)
    (sub : A ⊆ W) (unique : Set.InjOn code (A : Set I)) (score : I → ℚ)
    (nn : ∀ i∈M,0 ≤ score i)
    (eq : ∀ a∈A,∀ i∈M,code i=code a → fee i=score i) :
    ∑ a∈A,fee a ≤ ∑ i∈M,score i := by
  classical
  let _ : DecidableEq I := Classical.typeDecidableEq _
  let _ : DecidableEq J := Classical.typeDecidableEq _
  choose f mem val cost using fun a : ↥A => good a.val (sub a.property)
  have inj : Function.Injective f := by
    intro a b h
    exact Subtype.ext (unique a.property b.property ((val a).symm.trans
      ((congrArg code h).trans (val b))))
  have ss : A.attach.image f ⊆ M := by
    intro i h
    obtain ⟨d,_,rfl⟩ := mem_image.mp h
    exact mem d
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg ss (fun i h _ => nn i h))
  rw [sum_image inj.injOn,←sum_attach]
  exact sum_le_sum fun a _ => (cost a).trans_eq (eq a.val a.property _ (mem a) (val a))
end MaxFee
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
