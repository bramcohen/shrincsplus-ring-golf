import Uniform2754OrdinaryHistoryMuted
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754.Witness
open Contacts Cover Finset Paired Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 14000
variable {H : Type} [Fintype H] [DecidableEq H] {a : H → Path} {w : Path} {d : Fin 4}
 {r : H → Choice} {b : H → Run} {s : H → ℕ} {K : ℕ}
def withheld (d : Fin 4) : Choice → ℕ
 | .plain .dark => 0
 | .plain _ => 2^(d.val+1)-2
 | .muted .. => 2^(d.val+2)-2
def openOwners (r : H → Choice) (b : H → Run) :=
 univ.filter fun i => r i=.plain .dark ∧ b i=.dark
omit [DecidableEq H] in
omit [DecidableEq H] in
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754.Witness
