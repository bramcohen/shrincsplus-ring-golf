import RootEarlyExperiment
import RootPrefixTape
namespace Short2755.Primary.RootGame.Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 4200000
set_option maxRecDepth 15000
variable {G Msg D : Type} [DecidableEq G] [DecidableEq Msg]
 (P : Prm G D) (covered : List D → D → Prop)
 (mono : ∀ (a b : List D) (g : D), (∀ y ∈ a, y ∈ b) → covered a g → covered b g)
 (q L N : ℕ) (adv : Adv G Msg D)
def leave (b e : List D) (n : ℕ) : ℚ :=
 if N < n then 1 else
 2*(n:ℚ)*(if ∃ k < n, Xk covered (b.take q) e k then (1:ℚ)/n else 0)
include mono in
include mono in
end
end Short2755.Primary.RootGame.Counter92
