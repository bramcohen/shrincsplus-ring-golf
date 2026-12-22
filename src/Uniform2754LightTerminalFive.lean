import Uniform2754LightPackedSource

/-! UNTESTED. Candidate load-five terminal limits, rounded up from the merged seed values, and the terminal source
conditional on the packed mirror-slice check for exactly these limits.  The merged route is not used.  No `sorry`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Paired.Duty.Numeric Reuse Reuse.Later
noncomputable section
namespace Sources

def terminalFiveLimit : Bool → ℕ → ℕ
  | false, 0 => 3999 * 2^144 * 145 / 10^18 + 1
  | false, 1 => 3999 * 2^144 * 950 / 10^18 + 1
  | false, 2 => 3999 * 2^144 * 1110 / 10^18 + 1
  | false, 3 => 3999 * 2^144 * 520 / 10^18 + 1
  | true, 0 => 3999 * 2^144 * 12 / 10^20 + 1
  | true, 1 => 3999 * 2^144 * 10 / 10^20 + 1
  | _, _ => 0

theorem terminalSource_five
    (ok : PackedTerminal 5 (fun h w => terminalFiveLimit h w.k)) :
    TerminalSource 5 (fun h w => terminalFiveLimit h w.k) :=
  ok.source

#print axioms terminalSource_five
end Sources
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
