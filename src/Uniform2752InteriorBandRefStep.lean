import Uniform2752InteriorBandSieveKey
import Uniform2752InteriorBandArcIndex

/-! The reference cursor uses a one-based index into the sorted
arc list. The physical cursor stores the actual endpoints. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Ref
open Finset
open Uniform2752InteriorBandSieveRef (NA arcAt hiOf ok stepKey minList)
set_option autoImplicit false

def key (v : Profile.Key) : Uniform2752InteriorBandSieveRef.Key :=
  (v.m,v.g,v.a,v.z,v.e)

def lastAge (l : ℕ) := if l = 0 then 0 else Uniform2752InteriorBandSieveRef.age (l-1)

def prior (l : ℕ) := if l = 0 then 0 else hiOf l+1

def seen (z : Bool) (j : ℕ) := z || Uniform2752InteriorBandSieveRef.age j == 0

theorem next {x : Arc} (hx : x ∈ arcs) (l p : ℕ) (z : Bool) :
    (state l p z).next x = state (index x+1) (prior l) (seen z (index x)) := by
  simp [Cursor.next,state,prior,seen,Uniform2752InteriorBandSieveRef.loOf1,
    hiOf,Uniform2752InteriorBandSieveRef.lo,Uniform2752InteriorBandSieveRef.hi,
    Uniform2752InteriorBandSieveRef.age,at_index hx,record]
  apply Bool.eq_iff_iff.mpr
  simp [Fin.val_eq_zero_iff]

theorem age_next {x : Arc} (hx : x ∈ arcs) : lastAge (index x+1) = x.1.val := by
  simp [lastAge,Uniform2752InteriorBandSieveRef.age,at_index hx,record]

theorem base (l p : ℕ) (z : Bool) :
    key (Profile.baseKey ((state l p z).right-1) (lastAge l)) =
      Uniform2752InteriorBandSieveRef.baseKey l := by
  by_cases zero : l = 0
  · subst l; rfl
  simp [key,state,lastAge,zero,Profile.baseKey,Uniform2752InteriorBandSieveRef.baseKey,
    Uniform2752InteriorBandSieveRef.width]

theorem step {x : Arc} (hx : x ∈ arcs) (l p : ℕ) (z : Bool) (v : Profile.Key) :
    key (Profile.push ((state l p z).right-1) x v) = stepKey l (index x) (key v) := by
  have eq : (state l p z).right-1 = hiOf l := by
    by_cases zero : l = 0
    · subst l; rfl
    simp [state,zero]
  rw [eq]
  simp only [key,Profile.push,stepKey,Uniform2752InteriorBandSieveRef.lo,
    Uniform2752InteriorBandSieveRef.age,at_index hx,record]

abbrev Test := Uniform2752InteriorBandSieveRef.Key → ℕ

def score (l p : ℕ) (z : Bool) (f : Test) := ((minList l p z).map f).sum

def child (l p : ℕ) (z : Bool) (f : Test) (j : ℕ) :=
  if ok l p z j then score (j+1) (prior l) (seen z j) (f ∘ stepKey l j) else 0

private theorem flat (xs : List ℕ) (f : ℕ → List ℕ) :
    (xs.flatMap f).sum = (xs.map fun i => (f i).sum).sum := by
  induction xs <;> simp_all

set_option maxHeartbeats 1000000 in
theorem unfold_score (l p : ℕ) (z : Bool) (f : Test) :
    score l p z f = f (Uniform2752InteriorBandSieveRef.baseKey l) +
      ∑ j ∈ range NA, child l p z f j := by
  rw [score,Uniform2752InteriorBandSieveRef.minList_eq,List.map_cons,List.sum_cons,
    List.map_flatMap,flat,← List.sum_toFinset _ List.nodup_range,List.toFinset_range]
  refine congrArg (Nat.add (f (Uniform2752InteriorBandSieveRef.baseKey l))) ?_
  refine sum_congr rfl fun j _ => ?_
  by_cases h : ok l p z j = true <;> simp [child,score,h,prior,seen]

#print axioms unfold_score
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Ref
