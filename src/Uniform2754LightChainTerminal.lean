import Uniform2754T2Sources

/-! UNTESTED. The base case of the T2 chain from the terminal source and the terminal price test: `terminal_bound`
is exactly the `base` hypothesis of `chain` with `a = 3999` and `b = 4000`, so `chain_of_terminal` states the chain
conclusion for `TerminalSource` and `TerminalPrice` plus the per-stage `Stage` facts.  No `sorry`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Paired.Duty.Numeric Reuse Reuse.Later
open scoped Classical
noncomputable section
namespace Sources

theorem chain_of_terminal {q : ℕ} {i : Fin 3} {p : ℕ → Menu} {L : Bool → Window → ℕ}
    (src : TerminalSource q L) (test : TerminalPrice q (p 0) L)
    (step : ∀ m < 6, Stage (Event.width i) (7-(m+1)) q (p (m+1)) (p m))
    (m : ℕ) (hm : m ≤ 6) (h : Bool) (w : Window) (hw : domain q w) :
    (3999 * 999^m * H q) *
        slicedRoll 5 (Event.width i) q (fourFast gridUnit i q) m h true w ≤
      (4000 * 1000^m * rollUnit (Event.width i) q (rowUnit gridUnit q) m) *
        P q (p m) h true w :=
  chain (fun h w hw => terminal_bound src test i h w hw) step m hm h w hw

#print axioms chain_of_terminal
end Sources
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
