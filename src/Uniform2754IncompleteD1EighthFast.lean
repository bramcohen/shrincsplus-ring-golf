import Uniform2754IncompleteD1EighthStore

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

set_option Elab.async false

def eighthRateAt (k : ℕ) :=
  if k = 0 then maskRate 8 8 true 0 .old {} else
  if k = 1 then maskRate 8 8 true 1 .old {} else
  if k = 2 then maskRate 8 8 true 2 .old {} else
  if k = 3 then maskRate 8 8 true 3 .old {} else maskRate 8 8 true 4 .old {}

theorem eighthRateAtEq (k : ℕ) :
    eighthRateAt k = maskRate 8 8 true k .old {} := by
  unfold eighthRateAt
  split_ifs with h0 h1 h2 h3
  · rw [h0]
  · rw [h1]
  · rw [h2]
  · rw [h3]
  simp only [maskRate,closedMarks,min_eq_right (by omega : 4 ≤ k),min_self]

def fastLast (r : Row) (w : ℕ) (s : State) :=
  if s.marks = {} then
    (if s.pending then (if rebate r 8 s then 5 else 18) else 4) *
      eighthRateAt s.center * 2^(34-s.center) * (1 <<< (endLevel s*w))
  else eighthLast r w s

theorem fastLastEq (r : Row) (w : ℕ) : fastLast r w = eighthLast r w := by
  funext s
  rw [fastLast]
  split
  · rename_i empty
    rw [eighthRateAtEq,eighthLast,eighthPoint,empty]
  rfl

def fastLastFold (r : Row) (b : ℕ) := laneFold r 7 b (fastLast r b)

theorem fastLastFoldEq (r : Row) : fastLastFold r = laneSeven r := by
  funext b
  rw [fastLastFold,fastLastEq,laneSeven]

#print axioms fastLastFoldEq
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
