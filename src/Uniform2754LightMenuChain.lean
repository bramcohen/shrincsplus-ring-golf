import Uniform2754LightMenuFit

/-! UNTESTED. Solve the terminal prices first, then the stages in
reverse order. This defines a reference chain for any positive bases. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Paired.Duty.Numeric Reuse Reuse.Later
noncomputable section
set_option maxHeartbeats 3000000

namespace FitMenu

def chain (u q : ℕ) (base : ℕ → Menu) (L : Bool → Window → ℕ) : ℕ → Menu
  | 0 => fit q (4000 * 2^144) (base 0) (fun h w => L h w * H q)
  | m+1 =>
    let next := chain u q base L m
    let b := 7-(m+1)
    fit q (1000 * advanceUnit u b q 1) (base (m+1))
      (fun h w => 999 * ∑ n ∈ range (q+1), cost u b q next h w n)

theorem terminal (u q : ℕ) (base : ℕ → Menu) (L : Bool → Window → ℕ)
    (pos : Positive (base 0)) : TerminalPrice q (chain u q base L 0) L := by
  intro h w hw
  rw [chain]
  exact fit_covers (fun j v => L j v * H q) pos (by decide : 0 < 4000 * 2^144) h w hw

theorem step (i : Fin 3) (q : ℕ) (base : ℕ → Menu) (L : Bool → Window → ℕ)
    (m : ℕ) (hm : m < 6) (pos : Positive (base (m+1))) :
    Stage (Event.width i) (7-(m+1)) q (chain (Event.width i) q base L (m+1))
      (chain (Event.width i) q base L m) := by
  let b := 7-(m+1)
  have hu : Width (Event.width i) := by fin_cases i <;> unfold Width <;> decide
  have positive : 0 < 1000 * advanceUnit (Event.width i) b q 1 := by
    have hd := (Paired.validUnit hu (show b < 11 by unfold b; omega)).1
    have hr : 0 < radix b := by unfold radix; split_ifs <;> decide
    unfold advanceUnit Paired.Duty.Numeric.scale
    positivity
  intro h w hw
  let f := fun j v => 999 * ∑ n ∈ range (q+1),
    cost (Event.width i) b q (chain (Event.width i) q base L m) j v n
  have paid := fit_covers f pos positive h w hw
  conv_rhs => rw [budget, chain, ← mul_assoc]
  exact paid

#print axioms terminal
#print axioms step
end FitMenu
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
