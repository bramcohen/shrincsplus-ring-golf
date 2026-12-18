import Uniform2754ChainRepairPhysicalThird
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

structure Stored (a : H → Contacts.Path) (w : Contacts.Path) (A : Finset H) (i j : ℕ)
    (M : ℚ) : Prop extends Merged a w A i j M where
  ordinary : ∀ {V : Finset H} {t : ℕ} {y : Site}, t≤44 → V⊆A →
    (∀ x∈V,(a x).site t=y) → (∀ x∈V,laterSite (a x) w i t ∨ t=44) →
    Sparse a blank V t (tariff i j M true)
  later : ∀ {V : Finset H} {t : ℕ} {y : Site}, t≤44 → V⊆A →
    (∀ x∈V,(a x).site t=y) → i+1+12≤t → Sparse a blank V t (tariff i j M true / 3)

theorem store (small : j≤7)
    (real : ∀ x∈A,kept s d j (a x) w)
    (src : ∀ {V : Finset H} {r n : ℕ}, j≤r → r≤8 → V⊆A →
      (∀ x∈V,inGroup (a x) w (s+d.val) 8 r n) → Club a w V (s+d.val) r M) :
    Stored a w A (s+d.val) j M := by
  by_cases z : j=0
  · subst j
    have edge (x) (h : x∈A) := (real x h).resolve_right (by simp)
    have c := src le_rfl (by decide) (Subset.refl _) edge
    refine ⟨⟨?_,?_,zeroWindow c edge⟩,?_,?_⟩
    · have size : (options 8 0 (width 0)).card=1 := by decide +kernel
      simpa [tariff,size] using c.total (D:=options 8 0 (width 0)) edge
    · intro V k r n ord hi sz sub g
      exact c.cross ord hi sz sub g
    · intro V t y h sub dest ret
      rcases V.eq_empty_or_nonempty with e|⟨x,hx⟩
      · intro T st _
        have zt : T=∅ := eq_empty_of_forall_notMem (fun x hx => by have := st hx;simp [e] at this)
        rw [zt,card_empty,Nat.cast_zero,zero_mul];exact c.lowFee
      apply c.returnSite sub dest h
      unfold lag
      rcases ret x hx with look|look
      · obtain ⟨u,v,l⟩ := c.mark (sub hx)
        have := (delay v l c.width look).1
        omega
      have := c.first
      omega
    exact fun h sub dest age => discountedZero c h sub dest age
  let X := A.filter (fun x => inGroup (a x) w (s+d.val) 8 j (width j))
  let Y := A.filter (fun x => inGroup (a x) w (s+d.val) 8 (j+1) (width j))
  have front (x) (h : x∈X) : inGroup (a x) w (s+d.val) 8 j (width j) :=
    (mem_filter.mp h).2
  have back (x) (h : x∈Y) : inGroup (a x) w (s+d.val) 8 (j+1) (width j) :=
    (mem_filter.mp h).2
  have pair : PairGroup a w X Y (s+d.val) j M :=
    ⟨by omega,small,src (by omega) (by omega) (filter_subset _ _) front,
      src (by omega) (by omega) (filter_subset _ _) back,front,back⟩
  have e : A=X∪Y := by
    refine Subset.antisymm ?_ (union_subset (filter_subset _ _) (filter_subset _ _))
    intro x h
    rcases real x h with hx|hx
    · exact mem_union_left _ (mem_filter.mpr ⟨h,hx⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨h,hx.2⟩)
  rw [e]
  refine ⟨⟨?_,?_,pair.window⟩,?_,?_⟩
  · simpa [tariff,z] using pair.unused
  · intro V k r n ord hi sz sub g
    simpa [tariff,z] using pair.cross ord hi sz sub g
  · intro V t y h sub dest ret
    simpa [tariff,z] using pair.reuse h sub dest ret
  exact fun h sub dest age => discounted pair h sub dest age

theorem Stored.follow (m : Stored a w A i j M)
    (ord : i < s+d.val) (hi : s+d.val < 36) (small : r≤7) (sub : V⊆A)
    (real : ∀ x∈V,kept s d r (a x) w) :
    Stored a w V (s+d.val) r (tariff i j M true) :=
  store small real fun _ h sv e => m.next ord hi h (sv.trans sub) e

theorem Stored.third (m : Stored a w A i j M)
    (age : i+12 ≤ s+d.val+r) (hi : s+d.val < 36) (small : r≤7) (sub : V⊆A)
    (real : ∀ x∈V,kept s d r (a x) w) :
    Stored a w V (s+d.val) r (tariff i j M true / 3) := by
  have nn : 0≤tariff i j M true / 3 := by
    have e := m.later (V:=∅) (t:=s+d.val+1+r) (y:=w.site 0) (by omega)
      (empty_subset _) (by simp) (by omega)
    exact sparseNonneg a e
  refine store small real ?_
  intro W c z lo sz sv hit
  refine ⟨hi,sz,nn,fun x h => (hit x h).hit,?_⟩
  intro U u eq
  rcases U.eq_empty_or_nonempty with h|⟨x,hx⟩
  · intro T st _
    have zt : T=∅ := eq_empty_of_forall_notMem (fun x hx => by have := st hx;simp [h] at this)
    rw [zt,card_empty,Nat.cast_zero,zero_mul];exact nn
  exact m.later (y:=(a x).site (s+d.val+1+c)) (by omega) ((u.trans sv).trans sub)
    (fun y hy => eq y hy x hx) (by omega)

#print axioms Stored.third
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.Repair.Hybrid
