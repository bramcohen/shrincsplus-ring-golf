import Uniform2754HighSourceOrderedEventOrdPinFlow
import Uniform2754HighSourceOrderedEventOrdLab

/-! Splitting a set of pin labels between the two children of one vertex. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow
open Finset
open scoped Classical
noncomputable section
set_option maxRecDepth 6000
set_option maxHeartbeats 800000

theorem two_kids (x : Site) : kids {x} = {step x false, step x true} := by
  ext c
  simp [mem_kids, Bool.exists_bool, eq_comm]

theorem distinct (x : Site) : step x false ≠ step x true :=
  fun h => sh_ne_self x (step_partner h).symm

theorem fork (x : Site) (f : Site → PinFlow Pin) (A : Finset Pin) :
    (∑ g ∈ (Fintype.piFinset fun _ : Site => A.powerset).filter (Splits x A),
      ∏ c ∈ kids {x}, (f c).coeff (g c)) =
    (f (step x false) * f (step x true)).coeff A := by
  let l := step x false
  let r := step x true
  have hl : l ≠ r := distinct x
  have hk : kids {x} = {l,r} := two_kids x
  let S := (Fintype.piFinset fun _ : Site => A.powerset).filter (Splits x A)
  have right : ∀ g ∈ S, g r = A \ g l := by
    intro g hg
    obtain ⟨_,hd,hu⟩ := (mem_filter.mp hg).2
    rw [hk,biUnion_insert,singleton_biUnion] at hu
    rw [hk] at hd
    have h := disjoint_left.mp (hd l (by simp) r (by simp) hl)
    rw [← hu]
    ext p
    simp only [mem_sdiff, mem_union]
    exact ⟨fun hp => ⟨Or.inr hp,fun h' => h h' hp⟩,
      fun ⟨hp,hn⟩ => hp.resolve_left hn⟩
  rw [mul_coeff]
  refine sum_bij (fun g _ => g l) ?_ ?_ ?_ ?_
  · intro g hg
    exact Fintype.mem_piFinset.mp (mem_filter.mp hg).1 l
  · intro g hg g' hg' he
    change g l = g' l at he
    funext c
    by_cases hc : c ∈ kids {x}
    · rw [hk,mem_insert,mem_singleton] at hc
      rcases hc with rfl | rfl
      · exact he
      · exact (right g hg).trans (by rw [he,← right g' hg'])
    · exact ((mem_filter.mp hg).2.1 c hc).trans ((mem_filter.mp hg').2.1 c hc).symm
  · intro B hB
    have hb := mem_powerset.mp hB
    let g : Site → Finset Pin := fun c => if c = l then B else if c = r then A \ B else ∅
    have gl : g l = B := by simp [g]
    have gr : g r = A \ B := by simp [g,hl.symm]
    refine ⟨g,mem_filter.mpr ⟨Fintype.mem_piFinset.mpr ?_,?_,?_,?_⟩,gl⟩
    · intro c
      simp only [mem_powerset,g]
      split_ifs
      · exact hb
      · exact sdiff_subset
      · exact empty_subset _
    · intro c hc
      simp [hk] at hc
      simp [g,hc.1,hc.2]
    · intro c hc d hd hne
      simp only [hk,mem_insert,mem_singleton] at hc hd
      rcases hc with rfl|rfl <;> rcases hd with rfl|rfl <;> try contradiction
      · rw [gl,gr]
        exact disjoint_sdiff
      · rw [gl,gr]
        exact disjoint_sdiff.symm
    · rw [hk,biUnion_insert,singleton_biUnion,gl,gr,union_sdiff_of_subset hb]
  · intro g hg
    rw [hk,prod_pair hl,right g hg]

#print axioms fork
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow
