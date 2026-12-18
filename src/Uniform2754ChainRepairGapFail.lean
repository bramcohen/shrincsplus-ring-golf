import Uniform2754ChainRepairGapWord
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

open Cut Uniform2754.HighSource
variable {k : Fin 3} {n j : ℕ} {z : Core k} {P : Occurrence}
    {a : Fin n → Core k} {r : Ranks (Fin n)}
def Stops (w : Path) (a : Fin n → Path) (r : Ranks (Fin n)) (j : ℕ) :=
  ¬covered w a r j ∧ ∀ t<j,covered w a r t ∨ supply w a (t+1)

theorem fails (hp : ∀ a x,P k n a x → deepAt j k n a x) (v : Extras k n)
    (h : Cut.event k n P z a r v) :
    Stops (routeOf k z) (routeOf k ∘ a) r j := by
  let y := (reorder k n).symm (z,a,r,v)
  have t : Stops (target k y.2) (HPath k y.1) (trials k y.1 y.2) j := by
    have l := (hp y.1 y.2 h).2
    refine ⟨mt (trialEq k y.1 y.2 l.1).mp l.2.1,?_⟩
    intro i u
    have d : i<44 := lt_trans u l.1
    by_cases q : covered (target k y.2) (HPath k y.1) (trials k y.1 y.2) i
    · exact Or.inl q
    exact Or.inr (fromImmediate k y.1 y.2 d q
      ((l.2.2.2 i u).resolve_left (mt (trialEq k y.1 y.2 d).mpr q)))
  simpa only [target,HPath,trials,y,reorder,Equiv.coe_fn_symm_mk,Equiv.apply_symm_apply] using t

theorem fixedStops (hp : ∀ a x,P k n a x → deepAt j k n a x) {b : ℕ}
    (v : fixedCell j b z r P a ≠ 0) :
    ∃ s,Stops (routeOf k z) (routeOf k ∘ a) (clamp b r s) j := by
  have t : ∃ s x d,Cut.event k n P (patchCore (j+1) z x) a (clamp b r s) d := by
    by_contra! h
    apply v
    rw [fixedCell,enterEq]
    simp [observedAt,Masks.ind,h,avg]
  obtain ⟨s,x,d,e⟩ := t
  have f := fails hp d e
  have l := patchPrefix (j+1) z x
  refine ⟨s,?_,fun i hi => ?_⟩
  · simpa only [covered,Direct,GoodSend,Sibling,l.1 j (by omega),l.1 (j+1) (by omega),
      l.2 j (by omega)] using f.1
  simpa only [covered,Direct,GoodSend,Sibling,supply,l.1 i (by omega),l.1 (i+1) (by omega),
    l.2 i (by omega),Nat.add_sub_cancel] using f.2 i hi
#print axioms fixedStops
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest
