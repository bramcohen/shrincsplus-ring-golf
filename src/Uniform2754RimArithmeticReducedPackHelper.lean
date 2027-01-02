import ShrinkRankRows2752
import Uniform2754RimArithmeticDefReducedAtoms

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Reduced
open Pool

def R (p n : ℕ) : List ℕ := rankRows (quickRanks (frontPattern p)) n

def mkS (p n : ℕ) (rows : List ℕ)
    (h : test (quickRanks (frontPattern p)) ⟨frontPattern p, n, rows⟩ = true := by decide +kernel) :
    {r : Record // Good r} :=
  ⟨⟨frontPattern p, n, rows⟩, sound (quickRanks_eq (frontPattern p)) h⟩

end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Reduced
