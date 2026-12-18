import Alias29ColumnLocalLock
import Alias29ColumnPlayed
import Alias29ColumnWon
import Alias29ColumnKeygen
namespace Short2755.Primary.RootGame.Alias29.External.Projection
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open _root_.Alias29.Images _root_.Alias29.Contest _root_.Alias29.TableRun
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open Counter92 (Salt)
open _root_.Alias29.Digest (Answer)
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 310000
set_option maxRecDepth 2900
set_option exponentiation.threshold 10000
variable {S : Type} (w : Env S) (h : Hash) (sk : SecretKey) (d : Dig) (r : Starts) (T : DigTab)
namespace Local
variable (min : ∀ m, 1 ≤ usedAt h sk m)
open Experiment
variable (a : Player) (Q L : ℕ) (s : S) (pk : PublicKey)
include min in
theorem played (rel : OnPath w h sk d r T (a pk) 0 s) (perm : Stopped.permitted (Q-2) L)
    (kg : evalWithAnswerFn h (machinePrograms candidate .keygen sk) = some pk)
    (ok : succeeds a sk Q h w.coins) :
    Reached w h sk d r T pk (lastView w d r T a Q L s pk) := by
  obtain ⟨v,done,len,novel,checked,paid⟩ := won h w.coins sk a Q pk kg ok
  have key : 3 ≤ charge h sk := KeyFloor.three h sk
  have b : charge h sk + (acted h w.coins sk a pk).1.2.length ≤ (acted h w.coins sk a pk).2.1 :=
    length_le h sk w.coins _ _ min (a pk)
  have enough : (acted h w.coins sk a pk).2.1 < charge h sk + (Q-2) := by omega
  have permitted : (acted h w.coins sk a pk).1.2.length ≤ L := by
    change (acted h w.coins sk a pk).1.2.length ≤ 2^40 at len
    unfold Stopped.permitted at perm
    omega
  exact ⟨v,_,novel,checked,lockstep w h sk d r T min (a pk) v (charge h sk) 0 (Q-2) L s
    emptyCore (tinv_empty d r T) rel done enough permitted⟩
#print axioms played
end Local
end
end Short2755.Primary.RootGame.Alias29.External.Projection
