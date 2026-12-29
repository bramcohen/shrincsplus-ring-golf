import Uniform2752InteriorBandArcWalk
import Uniform2752InteriorBandSieveRef

/-! Give each physical arc its index in the reference list.
Strictly increasing starts force strictly increasing indices. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Ref
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8000

def record (x : Arc) : Uniform2752InteriorBandSieveRef.Arc :=
  (lo x,hi x,x.1.val,x.2.val)

theorem all_arcs : ∀ x ∈ arcs, record x ∈ Uniform2752InteriorBandSieveRef.arcs := by
  decide +kernel

def index (x : Arc) := Uniform2752InteriorBandSieveRef.arcs.idxOf (record x)

open Uniform2752InteriorBandSieveRef (NA arcAt loOf1 hiOf ok)

theorem lt {x : Arc} (hx : x ∈ arcs) : index x < NA := by
  rw [← Uniform2752InteriorBandSieveRef.arcs_length]
  exact List.idxOf_lt_length_iff.mpr (all_arcs x hx)

theorem at_index {x : Arc} (hx : x ∈ arcs) : arcAt (index x) = record x := by
  unfold arcAt index
  rw [List.getD_eq_getElem _ _ (List.idxOf_lt_length_iff.mpr (all_arcs x hx))]
  simp

theorem inject : Set.InjOn index ↑arcs := by
  intro x hx y hy eq
  have h := (at_index hx).symm.trans ((congrArg arcAt eq).trans (at_index hy))
  exact Prod.ext (Fin.ext (congrArg (fun t => t.2.2.1) h))
    (Fin.ext (congrArg (fun t => t.2.2.2) h))

def state (l p : ℕ) (z : Bool) : Cursor :=
  ⟨loOf1 l,if l = 0 then 0 else hiOf l + 1,p,z⟩

theorem accepted {l p : ℕ} {z : Bool} {x : Arc} (bound : l ≤ NA)
    (h : (state l p z).accept x) : ok l p z (index x) = true := by
  obtain ⟨hx,left,right,prior,zero⟩ := h
  have ix : l ≤ index x := by
    by_cases nil : l = 0
    · omega
    change loOf1 l ≤ lo x at left
    rw [loOf1,if_neg nil] at left
    have lt' : (arcAt (l-1)).1 < (arcAt (index x)).1 := by rw [at_index hx]; exact left
    have := Uniform2752InteriorBandSieveRef.index_of_lo_lt (l-1) (by omega) (index x) (lt hx) lt'
    omega
  have hi' : hiOf l < hi x := by
    by_cases nil : l = 0
    · rw [nil,hiOf,if_pos rfl]
      have e := Uniform2752InteriorBandSieveRef.arc_bounds (index x) (lt hx)
      change (arcAt (index x)).1 < (arcAt (index x)).2.1 ∧ _ at e
      rw [at_index hx] at e
      exact (Nat.zero_le _).trans_lt e.1
    simpa [state,nil] using right
  simp only [ok,Uniform2752InteriorBandSieveRef.lo,Uniform2752InteriorBandSieveRef.hi,
    Uniform2752InteriorBandSieveRef.age,at_index hx,record,Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨⟨⟨ix,Nat.lt_succ_of_le (max_le left prior)⟩,hi'⟩,?_⟩
  cases z
  · simp
  have nz : x.1.val ≠ 0 := fun eq => zero rfl (Fin.ext eq)
  simp [nz]

#print axioms accepted
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Ref
