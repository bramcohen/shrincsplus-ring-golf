import Uniform2754IncompleteD1SevenLimit
import Uniform2754IncompleteD1PackedCore

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

set_option Elab.async false

/-- Clear the count so that the continuation can be shared across all starting counts. -/
def middleRoute (r : Row) (t : ℕ) (s : State) (m : Marks) (v : Move) : State :=
  let flags := if t >= r.start && (v.extra || (t >= r.block && (s.center != 0 || v.fresh)))
    then s.flags ||| flag r t else s.flags
  ⟨v.center,0,v.pending,flags,s.group,
    if closing r t then {} else routeSorted (updated t s m v)⟩

def middleRate (r : Row) (t : ℕ) (s : State) (m : Marks) (v : Move) :=
  if closing r t then moveRate r t s v m else unit

def middleTerm (r : Row) (t : ℕ) (g : State → ℕ → ℕ) (s : State) (m : Marks) (a : ℕ)
    (v : Move) :=
  if v.weight = 0 then 0 else if v.added ≤ a then
    v.weight * 2^(132-v.shift) * middleRate r t s m v *
      g (middleRoute r t s m v) (a-v.added) else 0

def middleFold (r : Row) (t : ℕ) (g : State → ℕ → ℕ) (s : State) (a : ℕ) :=
  let n := s.center-s.marks.active.length
  ((splitMarks s.marks.active).map fun m =>
    ((List.range (n+1)).map fun j =>
      choose n j * ((youngMoves r t s (j+m.active.length)).map
        (middleTerm r t g s (quietMarks s m) a)).sum).sum).sum

theorem middleRouteEq (r : Row) (t : ℕ) (s : State) (m : Marks) (v : Move) :
    target r t s m v = {middleRoute r t s m v with count := s.count+v.added} := by
  simp only [target,middleRoute,routeSortedEq]

theorem middleFit {r : Row} {t i : ℕ} {s : State} {v : Move}
    (early : t ≠ r.last) (mem : v ∈ youngMoves r t s i)
    (m : Marks) (bound : m.active.length ≤ i) :
    (middleRoute r t s m v).marks.active.length ≤ v.center := by
  simp only [middleRoute,routeSortedEq]
  split
  · exact Nat.zero_le _
  exact youngFit early mem m bound

#print axioms middleRouteEq
#print axioms middleFit
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
