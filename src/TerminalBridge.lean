import RootEarlyFM
import RootGameCompare
namespace Short2755.Primary.RootGame
open Windows Coverage Credit RateAudit Finset
noncomputable section
variable {I : Type} [Fintype I] {μ : Law I} {q : ℕ}
def FactorialCount.terminal (a : FactorialCount μ q) : TerminalCount μ q where
 n := a.n
 bounded := a.bounded
 bound := fun ok z hz lo hi => fmBound a ok z hz lo hi
#print axioms FactorialCount.terminal
end
end Short2755.Primary.RootGame
