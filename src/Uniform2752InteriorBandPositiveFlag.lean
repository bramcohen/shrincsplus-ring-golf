import Uniform2752InteriorBandPositiveVec

/-! The first-date mix and the ordinary flag update preserve
nonnegativity for the plain and changed continuations. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands.Positive
open Uniform2752InteriorBandValue Uniform2752InteriorBandTargets
set_option autoImplicit false
noncomputable section

theorem mix {ds : QFlags} (ok : flags ds) (c : ℕ) (m : List ℕ) :
    pair (qmixRow ds c m) := by
  induction ds with
  | nil => exact ⟨le_rfl,le_rfl⟩
  | cons d ds ih =>
    rw [mix_cons]
    have h := ok d (by simp) c
    exact sum ⟨mul_nonneg h.1 (Nat.cast_nonneg _),mul_nonneg h.2 (Nat.cast_nonneg _)⟩
      (ih fun p hp => ok p (List.mem_cons_of_mem _ hp))

theorem table {ds : QFlags} (ok : flags ds) (rows : List (List ℕ)) :
    vec (rows.zipIdx.map fun p => qmixRow ds p.2 p.1) := by
  intro c
  rw [qat,List.getD,List.getElem?_map]
  cases e : rows.zipIdx[c]? with
  | none => exact ⟨le_rfl,le_rfl⟩
  | some v => exact mix ok v.2 v.1

theorem extras {V : QFlags} {Z : QChanges} (a : flags V) (b : pending Z) (fi : FlagIn) :
    flags ((Z.map fun dz => (dz.1,qadvance fi.plain dz.2 fi.f)) ++
      fi.locals.map fun dop => (dop.1,qadvance dop.2 V fi.f)) := by
  intro p hp
  rcases List.mem_append.mp hp with old|new
  · obtain ⟨dz,h,rfl⟩ := List.mem_map.mp old
    exact advance (b dz h) _ _
  obtain ⟨dop,_,rfl⟩ := List.mem_map.mp new
  exact advance a _ _

theorem flag {V : QFlags} {Z : QChanges} (a : flags V) (b : pending Z)
    (den front : ℕ) (first : Bool) (fi : FlagIn) :
    vec (qflagStep den front V Z first fi).1 ∧ flags (qflagStep den front V Z first fi).2 := by
  have ex := extras a b fi
  have plain := advance a fi.plain fi.f
  cases first <;> simp only [qflagStep,Bool.false_eq_true,if_false,if_true]
  · refine ⟨scale plain _,?_⟩
    intro p hp
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hp
    exact scale (ex x hx) _
  refine ⟨scale (table ?_ _) _,fun p hp => by simp at hp⟩
  intro p hp
  rcases List.mem_cons.mp hp with rfl|h
  · exact plain
  exact ex p h

#print axioms flag
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands.Positive
