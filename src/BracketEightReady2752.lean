import Uniform2752LargeSweepSchedule

/-!
# Entry 46 (`3.1.1.5.1`): `BracketEight`

Bracket characterization for the eight sweep endpoints (`true false`) and their
predecessor function `pred8` (`SweepEight2752.md`).
-/

set_option autoImplicit false

open Short2755.Primary.RootGame.Alias29.Reentry
open Short2755.Primary.RootGame.Alias29.Reentry.LargePort
open Short2755.Primary.RootGame.Alias29.Reentry.LargePort.SweepMatrix
open Finset
open scoped Classical

def pred8 (e : ℕ) : ℕ :=
  ((MiddleBand.endpoints true false).filter (· < e)).sup id

theorem Ready2752.BracketEight.checked
    {e m : ℕ} (he : e ∈ MiddleBand.endpoints true false) :
    MiddleBand.bracket (MiddleBand.endpoints true false) m e ↔
      m ≤ e ∧ (e = 1 ∨ pred8 e < m) := by
  have first : 1 ∈ MiddleBand.endpoints true false := by simp [MiddleBand.endpoints]
  have pos : ∀ f ∈ MiddleBand.endpoints true false, 1 ≤ f := by
    intro f hf
    simp [MiddleBand.endpoints] at hf
    omega
  constructor
  · rintro ⟨h, least⟩
    refine ⟨h, ?_⟩
    by_cases h1 : e = 1
    · exact Or.inl h1
    right
    have hm : 0 < m := by
      have := pos e he
      by_contra! z
      have := least 1 first (by omega)
      omega
    suffices pred8 e ≤ m - 1 by omega
    apply Finset.sup_le_iff.mpr
    intro f hf
    obtain ⟨mem, lt⟩ := Finset.mem_filter.mp hf
    change f ≤ m - 1
    by_contra! gt
    exact (not_le.mpr lt) (least f mem (by omega))
  · rintro ⟨h, one | gt⟩
    · exact ⟨h, fun f hf _ => one.le.trans (pos f hf)⟩
    refine ⟨h, fun f hf mf => ?_⟩
    by_contra! lt
    have le : f ≤ pred8 e := Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨hf, lt⟩)
    omega

#print axioms Ready2752.BracketEight.checked
