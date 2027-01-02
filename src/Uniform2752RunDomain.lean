import Uniform2752MaskScan
import Images2752
import Uniform2754ImagesDomain
import Uniform2754FinalGame21
/-!
# The 2,752 run domain and the final corollary at it

FailureScope §2 takes D to contain every one-block query and the other queries of the experiment.
For the 2,752 submission `images2752` against an opponent at the 2,752 sizes, that domain is
`runDomain2752 opponent := book ∪ InstallGame.domain (machinePrograms images2752) opponent`. This is
the 2,754 `runDomain` (Uniform2754FinalRun21) with the candidate service replaced by the 2,752
machine programs. `book` is the set of all one-block queries (`⟨0, b⟩`), which does not depend
on the size.

* `book_sub`, `domain_sub`: both containments, the hypotheses `eager` and `livePackets` take.
* `law_run`: the key law of the scan-defined 2,752 mask at `D = runDomain2752 opponent`.
* `sizes_eq`: `images2752.sizes = Alias29.U2752.size` (rfl), so opponents are `Adversary size`.

The packets (`livePackets`) and the `top` step at this domain are 2,754-service objects
(`Kept.Service`) and are not restated here.
-/
namespace Uniform2752.Reuse.Mask
open ShrincsGolf Finset
open Short2755.Primary.RootGame.Alias29.External
open Short2755.Primary.RootGame.Alias29.External.Experiment
open Alias29.Shortage Alias29.Shortage.Keys
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail
open Short2755.Primary.RootGame.FitsCert
noncomputable section
set_option autoImplicit false

theorem sizes_eq : Alias29.U2752.images2752.sizes = Alias29.U2752.size := rfl

/-- The 2,752 run domain. -/
def runDomain2752 (opponent : Adversary Alias29.U2752.images2752.sizes) : Finset Query :=
  Alias29.U2754.Images.Bank.book ∪
    InstallGame.domain (Alias29.Contest.machinePrograms Alias29.U2752.images2752) opponent

theorem book_sub (opponent : Adversary Alias29.U2752.images2752.sizes) :
    Alias29.U2754.Images.Bank.book ⊆ runDomain2752 opponent := subset_union_left

theorem domain_sub (opponent : Adversary Alias29.U2752.images2752.sizes) :
    InstallGame.domain (Alias29.Contest.machinePrograms Alias29.U2752.images2752) opponent ⊆
      runDomain2752 opponent := subset_union_right

/-- The key law of the scan-defined 2,752 mask at the 2,752 run domain. -/
theorem law_run (opponent : Adversary Alias29.U2752.images2752.sizes)
    (L : SecretKey → Layout (runDomain2752 opponent)) (S : Scans L) :
    Laws (original (runDomain2752 opponent)) (mask L (witness S)) :=
  law_scan L S

end
end Uniform2752.Reuse.Mask
