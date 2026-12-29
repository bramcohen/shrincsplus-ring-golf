import Uniform2752InteriorBandBlockLookup

/-! Identify the transition behind each change row by its
source, including the plain row of the first-date mixture. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands
open Uniform2752InteriorBandValue Uniform2752InteriorBandTargets
set_option autoImplicit false

theorem carried_mem {Z : QChanges} {d : ℕ} (present : carried Z d ≠ []) :
    (d,carried Z d) ∈ Z := by
  unfold carried at *
  cases h : Z.find? (fun p => p.1 == d) with
  | none => simp [h] at present
  | some p =>
    have found := List.find?_some h
    have eq : p.1 = d := beq_iff_eq.mp found
    have mem := List.mem_of_find?_eq_some h
    exact (show (d,p.2) ∈ Z by rw [← eq]; exact mem)

inductive ChangeSource (V : QFlags) (Z : QChanges) (fi : FlagIn) : ℕ → Op → QFlags → Prop
  | plain : ChangeSource V Z fi 0 fi.plain V
  | old {d W} : (d,W) ∈ Z → ChangeSource V Z fi d fi.plain W
  | localOp {d op} : (d,op) ∈ fi.locals → ChangeSource V Z fi d op V

theorem ChangeSource.entry {V : QFlags} {Z : QChanges} {fi : FlagIn} {d : ℕ} {op : Op} {W : QFlags}
    (src : ChangeSource V Z fi d op W) :
    (d,qadvance op W fi.f) ∈ changes V Z fi := by
  cases src with
  | plain => exact List.mem_cons_self
  | old h => exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.mpr ⟨_,h,rfl⟩))
  | localOp h => exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map.mpr ⟨_,h,rfl⟩))

theorem source_of_change {V : QFlags} {Z : QChanges} {fi : FlagIn} {d : ℕ} {v : QVec}
    (mem : (d,v) ∈ changes V Z fi) :
    ∃ op W, ChangeSource V Z fi d op W ∧ v = qadvance op W fi.f := by
  rw [changes,List.mem_cons,List.mem_append] at mem
  rcases mem with e|a|b
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact ⟨_,_,.plain,rfl⟩
  · obtain ⟨⟨u,W⟩,h,e⟩ := List.mem_map.mp a
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact ⟨_,_,.old h,rfl⟩
  obtain ⟨⟨u,op⟩,h,e⟩ := List.mem_map.mp b
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  exact ⟨_,_,.localOp h,rfl⟩

#print axioms source_of_change
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands
