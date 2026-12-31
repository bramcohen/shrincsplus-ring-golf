import Uniform2754HighSourceRollingRecurrence
import Uniform2754HighSourceRollingPhysical
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling
open Finset
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 13000
def run : List Step → Table → Table
 | [],T => T
 | S::L,T => roll S (run L T)
def seed (F : ℕ → ℕ → ℚ) : Table := fun p =>
 if p.a=0 ∧ p.c=0 ∧ p.d=0 then F p.centers p.b else 0
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling
