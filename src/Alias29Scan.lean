import Alias29Shortage
namespace Alias29.Shortage
open Finset ShrincsGolfCandidate.Match
open ShrincsGolfCandidate.Match.Shp Alias29.SearchCost
set_option maxHeartbeats 2000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000
abbrev Ans := BitVec 256
abbrev Node := BitVec 129
def HI_A : Nat := 131
def merkleNodeOf (ans : BitVec 256) : Node :=
 BitVec.ofNat 129 ((ans.extractLsb' 0 120).toNat + ((ans.extractLsb' 128 64).toNat % HI_A) * 2 ^ 120)
def rsd (b : Nat) (x : Node) : Fin (2 ^ b) := ⟨x.toNat % 2 ^ b, Nat.mod_lt _ (by positivity)⟩
end Alias29.Shortage
