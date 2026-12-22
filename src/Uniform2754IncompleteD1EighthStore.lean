import Uniform2754IncompleteD1LaneRanges

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

set_option Elab.async false

def laneSeven (r : Row) (b : ℕ) :=
  laneFold r 7 b (eighthLast r b)

def laneSix (r : Row) (w : ℕ) (d : LaneStore) (b : ℕ) :=
  laneFold r 6 b (d.lookup w (laneSeven r) b)

def laneFive (r : Row) (w : ℕ) (d e : LaneStore) (b : ℕ) :=
  laneFold r 5 b (e.lookup w (laneSix r w d) b)

theorem laneFiveEq {r : Row} {w : ℕ} {d e : LaneStore} (hd : d.valid w (laneSeven r))
    (he : e.valid w (laneSix r w d)) : laneFive r w d e = eighthPack r := by
  funext b
  rw [laneFive,LaneStore.lookupEq he,laneSix,LaneStore.lookupEq hd]
  rfl

theorem laneEightReady {r : Row} {w : ℕ} {d e l : LaneStore} (hd : d.valid w (laneSeven r))
    (he : e.valid w (laneSix r w d)) (hl : l.valid w (laneFive r w d e)) :
    l.valid w (eighthPack r) := by
  rw [laneFiveEq hd he] at hl
  exact hl

#print axioms laneEightReady
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
