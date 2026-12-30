import Uniform2752LargeFirstReadExitDate
import Uniform2752LargeFirstReadTollDates
import Uniform2752LargeFirstTrialTotal

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
open Finset SweepMatrix Contacts Paths Cases Refresh Retained.Prefix
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

open BoundaryFrame

theorem near_free (w : Path) (j : ℕ) (d : Fin 6) (b : Bool)
    (no : ¬ initialZeros w j (d.val+1)) :
    ∃ s, j < s ∧ s ≤ j+1+d.val ∧ nearChange w j d b = .free s := by
  let f := frame w j
  let x := 1024+((2^d.val : ℕ) : ℤ)
  let y : Site := ⟨absolute f d.val x,absolute_lt _ _ _⟩
  have mark : (frame w j).atSite d.val y (1024+((2^d.val : ℕ) : ℤ)) :=
    (absolute_eq f d.val x y).mpr rfl
  rcases terminal_change (by omega) mark b with ⟨eq,_⟩ | ⟨_,h⟩
  · exact (no ((at_arrival_iff (by omega) mark).mp eq)).elim
  exact h

theorem near_timed (w : Path) (j : ℕ) (d : Fin 6) (b : Bool) (hj : j < 36) :
    timed (nearChange w j d b) := by
  intro s hs
  by_cases run : initialZeros w j (d.val+1)
  · rw [nearChange,exit_case run] at hs
    split at hs <;> contradiction
  obtain ⟨a,_,hi,eq⟩ := near_free w j d b run
  rw [eq] at hs
  cases hs
  omega

theorem fixed_card (c : Change) : Fintype.card (Fixed c) =
    match c with
    | .forced _ => 1
    | _ => 0 := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  cases c with
  | forced s =>
    have eq (z : Fin 11) : must (compulsory (.forced s) z) =
        if z = Cases.block s then 1 else 0 := by
      by_cases e : z = Cases.block s <;> simp [compulsory,e,must]
    simp [eq]
  | normal | free => simp [compulsory,must]

theorem decline_card (w : Path) (j : ℕ) (d : Fin 6) (b : Bool) :
    Fintype.card (Declines w j d b) =
      if initialZeros w j (d.val+1) ∧ b = false then 1 else 0 := by
  split
  · rename_i h
    exact Fintype.card_eq_one_iff.mpr ⟨⟨(),h⟩,fun _ => Subsingleton.elim ..⟩
  · rename_i h
    exact Fintype.card_eq_zero_iff.mpr ⟨fun a => h a.property⟩

theorem exit_budget (k : Fin 3) (j : ℕ) (r : Ticket) (d : Fin 6) (b : Bool) (a : ℚ) :
    shareRate k j r d * a *
        (1/2 : ℚ)^Fintype.card (Fixed (nearChange (Event.path k r) j d b)) *
        (1/2 : ℚ)^Fintype.card (Declines (Event.path k r) j d b) = a / 2 := by
  rw [fixed_card,decline_card,shareRate]
  by_cases run : initialZeros (Event.path k r) j (d.val+1)
  · rw [nearChange,exit_case run]
    cases b <;> simp [run] <;> ring
  obtain ⟨s,_,_,eq⟩ := near_free _ _ _ b run
  rw [eq]
  simp [run]
  ring

#print axioms exit_budget
#print axioms near_timed
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
