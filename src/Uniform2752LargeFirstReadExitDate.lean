import Uniform2752LargeFirstReadJointCost
import Uniform2752LargeFirstTrialTie

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
open Finset SweepMatrix Contacts Paths Cases Refresh UnionLaw BoundaryFrame Retained.Prefix
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000

variable (w : Path) (j : ℕ) (d : Fin 6) (b : Bool)

def nearChange := scan (withExit w j (d.val+1) b) (d.val+1) j

abbrev Declines := { _u : Unit // initialZeros w j (d.val+1) ∧ b = false }

theorem near_forced (run : initialZeros w j (d.val+1)) (yes : b = true) :
    nearChange w j d b = .forced (j+1+d.val) := by
  rw [nearChange,exit_case run,yes,if_pos rfl,show j+(d.val+1) = j+1+d.val by omega]

theorem near_fixed (a : Fixed (nearChange w j d b)) :
    nearChange w j d b = .forced (j+1+d.val) := by
  let f := frame w j
  let x := 1024+((2^d.val : ℕ) : ℤ)
  let y : Site := ⟨absolute f d.val x,absolute_lt _ _ _⟩
  have mark : (frame w j).atSite d.val y (1024+((2^d.val : ℕ) : ℤ)) :=
    (absolute_eq f d.val x y).mpr rfl
  obtain ⟨s,hs,_⟩ := forced_date a
  unfold nearChange at hs ⊢
  rcases terminal_change (by omega) mark b with ⟨_,eq⟩ | ⟨_,u,_,_,eq⟩
  · rw [eq] at hs ⊢
    cases b
    · contradiction
    simp [show j+(d.val+1) = j+1+d.val by omega]
  rw [eq] at hs
  contradiction

#print axioms near_fixed
#print axioms near_forced
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
