import Uniform2754HighSourceOwnerPath
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
set_option maxHeartbeats 3500000
inductive Shape where
 | left | right | full
 deriving DecidableEq
def Shape.a : Shape → ℕ
 | .left => 0 | _ => 1
def Shape.b : Shape → ℕ
 | .right => 0 | _ => 1
abbrev Weights := ℕ × ℕ × ℕ
def late (s : Shape) : Weights := (1,1,1+s.b)
def window (s : Shape) (d : ℕ) : List Weights :=
 if d≥13 then [(1,1,1)]
 else if d=12 then [late s]
 else
 match s with
 | .full =>
   if d=11 then [(0,2,0),(1,1,2),(2,0,4)]
   else [(0,4,0),(1,1,2),(2,0,4),(0,0,8),(if d=10 then 4 else 8,0,0)]
 | .right =>
   if d=11 then [(2,0,2),(0,2,2),(1,1,1)]
   else [(2,0,2),(0,4,4),(1,1,1),(if d=10 then 4 else 8,0,0)]
 | .left =>
   if d=11 then [(1,0,4),(1,2,0),(1,1,2)]
   else [(1,0,4),(1,1,2),(2,4,0),(0,0,8)] ++ if d=10 then [] else [(4,0,0)]
def covered (s : Shape) (d : ℕ) (w : Weights) :=
 ∃ v ∈ window s d, w ≤ v
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
