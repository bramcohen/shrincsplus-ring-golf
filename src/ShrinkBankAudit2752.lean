import Uniform2754RimArithmeticDefDoubleBank
import Uniform2754RimArithmeticDefDoubleBankClosed2752
import Uniform2754RimArithmeticDefShutTargetBank
import Uniform2754RimArithmeticDefShutTargetBankClosed2752
import Uniform2754RimArithmeticDefShutSideBank
import Uniform2754RimArithmeticDefShutSideBankClosed2752
import Uniform2754RimArithmeticDefOneBank
import Uniform2754RimArithmeticDefOneBankClosed2752
import Uniform2754RimArithmeticEndLag
import Uniform2754RimArithmeticEndLagClosed2752
import Uniform2754RimArithmeticDefAB
import Uniform2754RimArithmeticDefABClosed2752
import Uniform2754RimArithmeticDefCompress
import Uniform2754RimArithmeticDefCompressClosed2752
import Uniform2754RimArithmeticDefReducedAtoms
import Uniform2754RimArithmeticDefReducedAtomsClosed2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

theorem doubleBank_agrees (p : List Bool) : ClosedBanks.doubleBank p = doubleBank p :=
  (doubleBank_eq p).symm
#print axioms doubleBank_agrees

theorem shutTargetBank_agrees (p : List Bool) : ClosedBanks.shutTargetBank p = shutTargetBank p :=
  (shutTargetBank_eq p).symm
#print axioms shutTargetBank_agrees

theorem shutSideBank_agrees (p : List Bool) : ClosedBanks.shutSideBank p = shutSideBank p :=
  (shutSideBank_eq p).symm
#print axioms shutSideBank_agrees

theorem oneBank_agrees (p : List Bool) : ClosedBanks.oneBank p = oneBank p :=
  (oneBank_eq p).symm
#print axioms oneBank_agrees

theorem lagBank_agrees (p : List Bool) : ClosedBanks.lagBank p = lagBank p :=
  by
    have hl (prev : Bool) (xs : List Bool) :
        ClosedBanks.lagFrom prev xs = lagFrom prev xs := by
      induction xs generalizing prev with
      | nil => rfl
      | cons v vs ih =>
        simp only [ClosedBanks.lagFrom, lagFrom, ih]
    rw [ClosedBanks.lagBank_eq, lagBank_eq]
    unfold ClosedBanks.lagData lagData ClosedBanks.lag lag
    rw [hl]
#print axioms lagBank_agrees

theorem abLookup_agrees (p : List Bool) : ClosedAB.abLookup p = abLookup p :=
  (abLookup_compute p).symm
#print axioms abLookup_agrees

theorem compressed_agrees (p : List Bool) (g : ℕ → ℕ → ℕ) :
    ((ClosedAB.abCompressed p).map fun z => z.2.2 * g z.1 z.2.1).sum =
    ((abCompressed p).map fun z => z.2.2 * g z.1 z.2.1).sum := by
  rw [ClosedAB.abCompressed_eq, abCompressed_eq, abLookup_agrees]
#print axioms compressed_agrees

theorem reduced_agrees (p : Pattern) :
    Reduced.ClosedBanks.quickRanks p = Reduced.quickRanks p :=
  (Reduced.ClosedBanks.quickRanks_eq p).trans (Reduced.quickRanks_eq p).symm
#print axioms reduced_agrees
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
