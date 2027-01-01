import Uniform2752LargeFirstReadAcquire

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

variable {X : Type} [DecidableEq X] [Fintype X] {R T : Finset X}

def assigned (R T : Finset X) :=
  (matchings R).filter fun f => residual R f = T

theorem off_iff {f : ↥R → Option X} (hf : f ∈ assigned R T) (z : ↥R) :
    f z = none ↔ z.val ∈ T := by
  rw [← (mem_filter.mp hf).2,residual,mem_filter]
  exact ⟨fun h => ⟨z.property,fun _ => h⟩,fun h => h.2 z.property⟩

def source (f : ↥R → Option X) (y : ↥(R \ T)) : X :=
  (f ⟨y.val,(mem_sdiff.mp y.property).1⟩).getD y.val

theorem at_source {f : ↥R → Option X} (hf : f ∈ assigned R T) (y : ↥(R \ T)) :
    f ⟨y.val,(mem_sdiff.mp y.property).1⟩ = some (source f y) := by
  unfold source
  cases eq : f ⟨y.val,(mem_sdiff.mp y.property).1⟩ with
  | none => exact ((mem_sdiff.mp y.property).2 ((off_iff hf _).mp eq)).elim
  | some => rfl

theorem source_unique {f : ↥R → Option X} (hf : f ∈ assigned R T) :
    Function.Injective (source (T := T) f) := by
  intro a b eq
  have h := at_source hf a
  rw [eq] at h
  have same := (mem_filter.mp (mem_filter.mp hf).1).2 _ _ _ h (at_source hf b)
  exact Subtype.ext (congrArg (fun z : ↥R => z.val) same)

theorem source_inj : Set.InjOn (source (R := R) (T := T)) ↑(assigned R T) := by
  intro f hf g hg eq
  funext z
  by_cases mem : z.val ∈ T
  · exact ((off_iff hf z).mpr mem).trans ((off_iff hg z).mpr mem).symm
  let y : ↥(R \ T) := ⟨z.val,mem_sdiff.mpr ⟨z.property,mem⟩⟩
  exact (at_source hf y).trans ((congrArg some (congrFun eq y)).trans (at_source hg y).symm)

theorem edges_source {f : ↥R → Option X} (hf : f ∈ assigned R T) (e : X → X → ℚ) :
    edges e R f = ∏ y : ↥(R \ T), e (source f y) y.val := by
  let g (z : X) := if h : z ∈ R then choice (fun _ => (1:ℚ)) (fun x y => e x y) z (f ⟨z,h⟩) else 1
  have eq : edges e R f = ∏ z ∈ R, g z := by
    rw [edges,← prod_attach R]
    refine prod_congr rfl fun z _ => ?_
    unfold g
    rw [dif_pos z.property]
    change _ = choice (fun _ => (1:ℚ)) (fun x y => e x y) z.val (f z)
    cases f z <;> rfl
  rw [eq,← prod_subset (show R \ T ⊆ R from sdiff_subset) (f := g) (by
    intro z hz bad
    have mem : z ∈ T := by by_contra h; exact bad (mem_sdiff.mpr ⟨hz,h⟩)
    unfold g
    rw [dif_pos hz,(off_iff hf ⟨z,hz⟩).mpr mem]; rfl),← prod_attach]
  refine prod_congr rfl fun z _ => ?_
  unfold g
  rw [dif_pos (mem_sdiff.mp z.property).1,at_source hf z]
  rfl

#print axioms source_inj
#print axioms edges_source
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
