import Uniform2754IncompleteD1UniformStep

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

set_option Elab.async false

/-- The date-dependent coefficients while only fresh draws are enabled.
Each move still records the increment to the count. -/
def youngDraw (r : Row) (t : ℕ) (s : State) (i next w : ℕ) :=
  let far := point r.width t 1024 true
  let near := point r.width t 2049 true
  let inner := point r.width (t+1) 1024 true
  let outer := point r.width (t+1) 1023 true
  let d := s.center+2
  [Move.mk next false 1 s.pending .skip (w*(near+far)) (d+49) true,
   Move.mk next false 1 true .leave (w*far) (d+48+(rebate r t s && !s.pending).toNat) true,
   Move.mk (next+1) false 1 s.pending .join (w*near) (d+49) true] ++
    if i == s.center then [Move.mk next true 2 s.pending .skip (w*inner*outer) (d+96) true]
    else []

def youngMode (r : Row) (t : ℕ) (s : State) (i mode : ℕ) :=
  let serves := s.pending && mode == 0
  let next := i + (mode == 2).toNat
  let w := if s.pending then
      if serves then (if rebate r t s then 3 else 12) else (if rebate r t s then 1 else 3)
    else 4
  let idle := if t == r.last || serves || s.center != 0 then
      let test := if t == r.last || (!serves && i == s.center) then Check.old else Check.skip
      [Move.mk next false 0 s.pending test w (s.center+2) false]
    else []
  if t == r.last then idle else idle ++ youngDraw r t s i next w

def youngMoves (r : Row) (t : ℕ) (s : State) (i : ℕ) :=
  (List.range (if s.pending then 3 else 1)).flatMap (youngMode r t s i)

theorem youngCount (r : Row) (t : ℕ) (s : State) (i c : ℕ) :
    youngMoves r t {s with count := c} i = youngMoves r t s i := rfl

#print axioms youngCount
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
