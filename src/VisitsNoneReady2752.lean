import R3uCalls2752
import R3uVisits2752

noncomputable section
namespace Uniform2752.Reuse.Mask.LogRows
open Alias29.Shortage (Ans)
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 3000000

open ShrincsGolf Alias29.U2754.Images
open Short2755.Primary.RootGame.FitsCert
open Uniform2752.CountScreen (newCT)
attribute [local irreducible] layoutDeep

private theorem separate_iff_none {J : Type} {l : ℕ} (a : Paid J l)
    (run : Tri l → Fin (newCT (l+1)) → (J → Ans) → Prop) :
    SeparateFrom a run ↔
    ∀ t c v, run t c v → (a.successes t c).select v = none := by
  constructor
  · intro sep t c v hr
    unfold Cylinders.select
    by_cases h : ∃ o, ∃ r, (a.successes t c).success r o ∧ Cylinders.matchesBlock r v
    · rcases h with ⟨o, r, good, same⟩
      exact (sep t c v r o good same hr).elim
    · exact dif_neg h
  · intro hnone t c v r o good same hr
    have eq := hnone t c v hr
    unfold Cylinders.select at eq
    have hex : ∃ o', ∃ r', (a.successes t c).success r' o' ∧ Cylinders.matchesBlock r' v :=
      ⟨o, r, good, same⟩
    rw [dif_pos hex] at eq
    exact Option.noConfusion eq

theorem _root_.Ready2752.VisitsNone.checked
  {D : Finset Query} (C : Calls D) :
    SeparateVisits C ↔
      (∀ d t c v, paidVisit (D := D) (0,0,0,d) .ht2 t c v →
        ((C.ht2 d).successes t c).select v = none) ∧
      (∀ s t c v, paidVisit (D := D) (0,0,s) .ht1 t c v →
        ((C.ht1 s).successes t c).select v = none) ∧
      (∀ b t c v, paidVisit (D := D) (0,b) .ht0 t c v →
        ((C.ht0 b).successes t c).select v = none) := by
  constructor
  · intro sep
    exact ⟨fun d => (separate_iff_none (C.ht2 d) _).mp (sep.top d),
      fun s => (separate_iff_none (C.ht1 s) _).mp (sep.suffix s),
      fun b => (separate_iff_none (C.ht0 b) _).mp (sep.branch b)⟩
  · rintro ⟨ht, hs, hb⟩
    exact ⟨fun d => (separate_iff_none (C.ht2 d) _).mpr (ht d),
      fun s => (separate_iff_none (C.ht1 s) _).mpr (hs s),
      fun b => (separate_iff_none (C.ht0 b) _).mpr (hb b)⟩

#print axioms _root_.Ready2752.VisitsNone.checked
end Uniform2752.Reuse.Mask.LogRows
end
