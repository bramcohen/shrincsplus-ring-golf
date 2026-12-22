import Uniform2754IncompleteD1YoungRoute
import Uniform2754IncompleteD1MaskRate

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

set_option Elab.async false

def sevenEnd (r : Row) (s : State) (a : ℕ) :=
  if a = 0 then
    (if s.pending then (if rebate r 7 s then 5 else 18) else 4) *
    maskRate 7 7 true s.center .old s.marks * 2^(32-s.center)
  else 0

def youngTerm (t : ℕ) (g : State → ℕ → ℕ) (s : State) (m : Marks) (a : ℕ) (v : Move) :=
  if v.weight = 0 then 0 else if v.added ≤ a then
    v.weight * 2^(132-v.shift) * g (youngRoute t s m v) (a-v.added) else 0

def youngStep (r : Row) (t : ℕ) (g : State → ℕ → ℕ) (s : State) (a : ℕ) :=
  let n := s.center-s.marks.active.length
  ((splitMarks s.marks.active).map fun m =>
    ((List.range (n+1)).map fun j =>
      choose n j * ((youngMoves r t s (j+m.active.length)).map
        (youngTerm t g s (quietMarks s m) a)).sum).sum).sum

def sevenKernel (r : Row) := youngStep r 5 (youngStep r 6 (sevenEnd r))

#print axioms sevenKernel
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
