import Uniform2754ChainLateProofProfile
import Alias29HeavySum
import Uniform2754LatePrefixQuote

/-!
Projected profile mass. The integer numerator is shared across all
subsequent uses of one profile. The cap is included exactly once.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
noncomputable section

def prefixRow (k : Fin 3) (n j : ℕ) : Prefix.Row := ⟨16 * 2^k.val, n, j⟩

def prefixMass (k : Fin 3) (n j : ℕ) (p : Profile) : ℚ :=
  Load.unitCap k * ((Prefix.numerator Prefix.rankPrice (prefixRow k n j)
    p.recent p.high p.mid : ℚ) / 2^256)

#print axioms prefixMass
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
