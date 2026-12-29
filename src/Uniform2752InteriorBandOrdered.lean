import Uniform2752InteriorFoldSieve
import Uniform2752InteriorBandSmallCells

/-! Expand the ordered polynomial into actual distinct finite lists.
Zero-weight boundary markers never have to be represented. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Small
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false

def ordered : (k : ℕ) → Finset Marker → Finset (Fin k → Marker)
  | 0, _ => univ
  | k+1, S => S.biUnion fun x => (ordered k (S.erase x)).image (fun p => Fin.cons x p)

theorem ordered_sum_eq (w : Marker → ℚ) (k : ℕ) (S : Finset Marker) :
    ∑ p ∈ ordered k S, (∏ j, w (p j)) = ordSum w k S := by
  induction k generalizing S with
  | zero => simp [ordSum,ordered]
  | succ k ih =>
    rw [ordSum,ordered,sum_biUnion]
    · refine sum_congr rfl fun x hx => ?_
      rw [sum_image,← ih,mul_sum]
      · refine sum_congr rfl fun p hp => ?_
        simp [Fin.prod_univ_succ]
      intro p hp q hq e
      funext i
      simpa using congrFun e i.succ
    intro x hx y hy ne
    refine disjoint_left.mpr fun p hp hq => ?_
    obtain ⟨a,_,rfl⟩ := mem_image.mp hp
    obtain ⟨b,_,e⟩ := mem_image.mp hq
    exact ne (by simpa using congrFun e.symm 0)

theorem ordered_distinct {k : ℕ} {S : Finset Marker} {p : Fin k → Marker}
    (hp : p ∈ ordered k S) : (∀ j, p j ∈ S) ∧ Function.Injective p := by
  induction k generalizing S with
  | zero => exact ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  | succ k ih =>
    rw [ordered] at hp
    obtain ⟨x,hx,hp⟩ := mem_biUnion.mp hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    obtain ⟨mem,inj⟩ := ih hq
    have diff (i : Fin k) := (mem_erase.mp (mem i)).1
    constructor
    · intro j
      cases j using Fin.cases with
      | zero => simpa using hx
      | succ i => simpa using (mem_erase.mp (mem i)).2
    intro i j
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp [diff,Ne.symm (diff _),inj.eq_iff]

def supported (k : ℕ) (S : Finset Marker) :=
  (ordered k S).filter fun p => ∀ i, inside (p i)

theorem supported_sum (G : Finset ℤ) (k : ℕ) (S : Finset Marker) :
    ∑ p ∈ supported k S, (∏ j, weight G (p j)) = ordSum (weight G) k S := by
  rw [← ordered_sum_eq]
  refine sum_subset (filter_subset _ _) ?_
  intro p hp absent
  obtain ⟨j,hj⟩ := not_forall.mp (fun h => absent (mem_filter.mpr ⟨hp,h⟩))
  exact prod_eq_zero (mem_univ j) (by simp [weight,part,hj])

#print axioms supported_sum
#print axioms ordered_distinct
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Small
