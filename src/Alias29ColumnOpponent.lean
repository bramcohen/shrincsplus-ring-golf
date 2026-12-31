import Alias29ColumnTrace
namespace Short2755.Primary.RootGame.Alias29.External.Projection
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open Counter92 (Salt)
open _root_.Alias29.Digest (Answer)
open _root_.Alias29.Images ShrincsGolf
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 750000
set_option maxRecDepth 8000
set_option exponentiation.threshold 10000
abbrev Sig := Bytes candidate.sizes.signature
abbrev Coins := ℕ × ℕ → ℕ
def coin (tp : Coins) (i n : ℕ) : Fin (n+1) :=
 ⟨tp (i,n) % (n+1),Nat.mod_lt _ (Nat.succ_pos n)⟩
structure Env (S : Type) where
 coins : Coins
 frame : Query → Option (Salt × Message)
 fiber : S → Salt → Message → Option Answer → BitVec 256 × S
 other : S → Query → BitVec 256 × S
 signed : S → Message → Option (Salt × Answer) → Option Sig × S
 salt : Sig → Salt
variable {S E α : Type} (w : Env S)
end
end Short2755.Primary.RootGame.Alias29.External.Projection
