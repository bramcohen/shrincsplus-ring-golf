import Uniform2754HighSourceOrderedEventOrdForestJoint
import Uniform2754HighSourceOrderedEventOrdForestCoord
import Uniform2754HighSourceOrderedEventOrdPinFlow

/-! At a path site at most one occurrence can carry a nonempty label.
The sibling is a root. Continuing down the path forces every such
occurrence to claim the same first marked path site. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow
open Finset ForestJoint ForestMass
open scoped Classical
noncomputable section
set_option maxRecDepth 8000
set_option maxHeartbeats 1500000

variable {path : ℕ → Site} {bits : ℕ → Bool}
  (hp : ∀ t, path (t+1) = step (path t) (bits t))
  {P A B : Finset Pin} {E : Field} {b : ℕ → ℚ} {t m : ℕ}
local notation "R" => fullRoots path bits
local notation "L" => label R b P E

include hp in
theorem path_next (ht : t + (m+1) ≤ 46) (ha : A ⊆ P)
    (hn : (t,path t) ∉ P) (h : L (m+1) t (path t) A ≠ 0) :
    ∃ U ⊆ A, L m (t+1) (path (t+1)) U ≠ 0 := by
  simp only [label] at h
  split at h
  · contradiction
  rename_i hguard
  have hc := right_ne_zero_of_mul h
  rw [erase_eq_of_notMem (fun hm => hn (ha hm)),ForestJoint.cost] at hc
  obtain ⟨g,hg,hval⟩ := exists_ne_zero_of_sum_ne_zero hc
  obtain ⟨hsub,_,_,he⟩ := mem_filter.mp hg
  have hu : A.Nonempty := nonempty_iff_ne_empty.mpr (fun h => hguard (Or.inl h))
  obtain ⟨p,hp'⟩ := hu
  rw [← he] at hp'
  obtain ⟨c,hc,hpc⟩ := mem_biUnion.mp hp'
  have hd : g c ⊆ A := mem_powerset.mp (Fintype.mem_piFinset.mp hsub c)
  have hv : leg R P E (L m) t (path t) c (g c) ≠ 0 := by
    intro hz
    exact hval (prod_eq_zero hc hz)
  rw [leg,if_neg (nonempty_iff_ne_empty.mp ⟨p,hpc⟩)] at hv
  split at hv
  · contradiction
  have hl := right_ne_zero_of_mul hv
  have heq : c = path (t+1) := by
    obtain ⟨x,hx,u,rfl⟩ := (mem_kids _ _).mp hc
    rw [mem_singleton] at hx
    subst x
    by_cases hb : u = bits t
    · rw [hb,hp]
    have hu : u = !bits t := by revert hb; cases bits t <;> cases u <;> simp
    have hm : m ≠ 0 := by intro he; subst m; simp [label] at hl
    have hr : step (path t) u ∈ R (t+1) := by
      rw [fullRoots,if_pos (by omega),mem_singleton,Nat.add_sub_cancel,rt,hu]
    cases m with
    | zero => simp [label] at hl
    | succ m => simp [label,hr] at hl
  exact ⟨g c,hd,by rwa [← heq]⟩

include hp in
theorem path_disjoint_zero (ht : t + m ≤ 46) (ha : A ⊆ P) (hb : B ⊆ P)
    (hd : Disjoint A B) : L m t (path t) A * L m t (path t) B = 0 := by
  induction m generalizing t A B with
  | zero => simp [label]
  | succ m ih =>
    by_cases hn : (t,path t) ∈ P
    · by_cases h : (t,path t) ∈ A
      · have h' := disjoint_left.mp hd h
        simp [label,hn,h']
      · simp [label,hn,h]
    by_cases hx : L (m+1) t (path t) A = 0
    · rw [hx,zero_mul]
    by_cases hy : L (m+1) t (path t) B = 0
    · rw [hy,mul_zero]
    obtain ⟨U,hu,hu'⟩ := path_next hp ht ha hn hx
    obtain ⟨V,hv,hv'⟩ := path_next hp ht hb hn hy
    exact (mul_ne_zero hu' hv' (ih (t := t+1) (by omega) (hu.trans ha)
      (hv.trans hb) (hd.mono hu hv))).elim

include hp in
theorem path_square_zero (ht : t + m ≤ 46) (ha : A ⊆ P) :
    let branchFlow : PinFlow Pin := ⟨L m t (path t)⟩
    (branchFlow * branchFlow).coeff A = 0 := by
  dsimp only
  rw [mul_coeff]
  refine sum_eq_zero fun U hu => ?_
  exact path_disjoint_zero hp ht ((mem_powerset.mp hu).trans ha)
    (sdiff_subset.trans ha) (disjoint_left.mpr fun _ hu hs => (mem_sdiff.mp hs).2 hu)

#print axioms path_square_zero
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow
