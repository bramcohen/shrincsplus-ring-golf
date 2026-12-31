import RootGate
namespace Short2755.Primary.Grid.Join.CoverageSplit.Ledger.Terminal.Rank
open Shared ShrincsGolfCandidate.CodeW Windows Credit Coverage Finset
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 4000
abbrev Path := Fin 64 × ((r : Fin 14) → L r.castSucc)
abbrev Word := Fin 255
abbrev Tape := Fin 14 → Word
abbrev Matrix (q : ℕ) := Fin 14 → Fin q → Word
def pack (p : Path) (w : Tape) : Front := (p.1,p.2,w)
def tag (p : Path) (w : Tape) := attach (pack p w) (0,0)
variable {q : ℕ}
variable (U : ℕ) (p : Path) (w z : Tape)
def digit (s : Fin 14) (a : Word) (d : ℕ) := (digitsOf s a).getD d 0
variable (P : Fin q → Path) (M N : Matrix q)
def endpoint (p : Path) (r d : ℕ) := RootPrice.sib U (tag p 0) r d
variable (i : Fin 31) (B : Fin (load i) → Path) (R : Matrix (load i)) (j : Fin 512)
end
end Short2755.Primary.Grid.Join.CoverageSplit.Ledger.Terminal.Rank
