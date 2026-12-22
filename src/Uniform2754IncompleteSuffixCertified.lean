import Uniform2754IncompleteSeedCertified
import Uniform2754IncompletePathCertified
import Uniform2754IncompletePrefixCover
import Uniform2754IncompleteGridCuts
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Uniform2754.GridCalc (referenceCuts)
open Terminal EarlyCut

theorem referenceSuffix {t q : ℕ} (A : Row t) (roots : A.roots = Terminal.grid)
    (rho : A.rho = repairPrice) (lo : 4 ≤ q) (hi : q ≤ 28) : SuffixChecks A q :=
  ⟨referenceCuts A roots rho Seed.seedChecked, PathBill.pathChecked q lo hi⟩

#print axioms referenceSuffix
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
