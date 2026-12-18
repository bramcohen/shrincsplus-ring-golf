import Uniform2754ChainRepairWindow
import Uniform2754ChainRepairPhysicalPacked
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.Repair.Hybrid
open Contacts Cover PhysicalRanks Finset Paired Paths _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 10000
variable {H : Type} [DecidableEq H] {V A : Finset H} {t : H → Ticket}
variable {s q z : ℕ} {w : Contacts.Path}
variable {d : Fin 4} {j r g : ℕ} {a : H → Contacts.Path}
variable {i k n : ℕ} {M : ℚ}

structure Merged (a : H → Contacts.Path) (w : Contacts.Path) (A : Finset H) (i j : ℕ)
    (M : ℚ) : Prop where
  endCost : (A.card : ℚ) ≤ tariff i j M false
  next : ∀ {V : Finset H} {k r n : ℕ}, i<k → k<36 → r≤8 → V⊆A →
    (∀ x∈V, inGroup (a x) w k 8 r n) → Club a w V k r (tariff i j M true)
  final : 26 ≤ i → Window a w A i j M

theorem merge (small : j≤7)
    (real : ∀ x∈A,kept s d j (a x) w)
    (src : ∀ {V : Finset H} {r n : ℕ}, r≤8 → V⊆A →
      (∀ x∈V,inGroup (a x) w (s+d.val) 8 r n) → Club a w V (s+d.val) r M) :
    Merged a w A (s+d.val) j M := by
  by_cases z : j=0
  · subst j
    have edge (x) (h : x∈A) := (real x h).resolve_right (by simp)
    have c := src (by decide) (Subset.refl _) edge
    refine ⟨?_,?_,zeroWindow c edge⟩
    · have size : (options 8 0 (width 0)).card=1 := by decide +kernel
      simpa [tariff,size] using c.total (D:=options 8 0 (width 0)) edge
    intro V k r n ord hi sz sub g
    exact c.cross ord hi sz sub g
  let X := A.filter (fun x => inGroup (a x) w (s+d.val) 8 j (width j))
  let Y := A.filter (fun x => inGroup (a x) w (s+d.val) 8 (j+1) (width j))
  have front (x) (h : x∈X) : inGroup (a x) w (s+d.val) 8 j (width j) :=
    (mem_filter.mp h).2
  have back (x) (h : x∈Y) : inGroup (a x) w (s+d.val) 8 (j+1) (width j) :=
    (mem_filter.mp h).2
  have pair : PairGroup a w X Y (s+d.val) j M :=
    ⟨by omega,small,src (by omega) (filter_subset _ _) front,
      src (by omega) (filter_subset _ _) back,front,back⟩
  have e : A=X∪Y := by
    refine Subset.antisymm ?_ (union_subset (filter_subset _ _) (filter_subset _ _))
    intro x h
    rcases real x h with hx|hx
    · exact mem_union_left _ (mem_filter.mpr ⟨h,hx⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨h,hx.2⟩)
  rw [e]
  refine ⟨?_,?_,pair.window⟩
  · simpa [tariff,z] using pair.unused
  intro V k r n ord hi sz sub g
  simpa [tariff,z] using pair.cross ord hi sz sub g

theorem Merged.follow (m : Merged a w A i j M)
    (ord : i < s+d.val) (hi : s+d.val < 36) (small : r≤7) (sub : V⊆A)
    (real : ∀ x∈V,kept s d r (a x) w) :
    Merged a w V (s+d.val) r (tariff i j M true) :=
  merge small real fun h sv e => m.next ord hi h (sv.trans sub) e

#print axioms Merged.follow
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.Repair.Hybrid
