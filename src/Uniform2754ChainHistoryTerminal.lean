import Uniform2754ChainHistoryFlow
import Alias29ContactsPairEnd
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.ChainHistory
open Contacts Finset PhysicalRanks DeltaReturn
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 14000
def targetMass : Kind → ℚ
 | .center => 1
 | _ => 0
theorem center_eq (g : Status) : (g.live.toNat : ℚ) = targetMass (kind 11 g) := by
 cases g <;> simp only [kind,ageKind,Status.live] <;> (try split_ifs) <;> norm_num [targetMass]
variable {X H : Type} [Fintype H] [DecidableEq H] {u : ℕ} {p : X → Path}
 {key : X → Fin u} {w : Path} {S : H → Finset X} {M : H → ℚ} {g : H → Status}
def cohort (g : H → Status) (c : Kind) := univ.filter fun j => kind 11 (g j) = c
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.ChainHistory
