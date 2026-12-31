import Std
namespace Alias29.Cycles
set_option maxHeartbeats 2000000
def profiles : List (List Nat) :=
 [[7668,1473,966,404,201,112,92],[8298,1534,990,413,206,116,72,63],
  [9318,2294,1193,450,216,120,99],[7183,1492,543,274,134,115,112],
  [6839,1965,1096,157,76]]
def bits : List (List Nat) :=
 [[6,8,9,7,6,5,5],[6,8,9,7,6,5,4,4],[6,9,9,7,6,5,5],
  [19,8,7,6,4,4,4],[6,9,9,4,4]]
def h (i : Nat) := [8,9,8,8,4,5,6].getD i 0
def deep (i : Nat) := [256,480,256,156,16,32,64].getD i 0
def nonce (i : Nat) := [10,9,10,12,422].getD (min 4 i) 0
def cap (i d : Nat) := ((profiles.getD (min 4 i) []).getD d 0)
def mb (i d : Nat) := if d+1 = h i then (if 4 ≤ i then 7 else 0)
 else ((bits.getD (min 4 i) []).getD d 0)
def offers := 898520+1064219+1328199
def cutoff := 3744996*101/4
def ring := 352+45+147
end Alias29.Cycles
