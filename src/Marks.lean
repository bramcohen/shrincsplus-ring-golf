import TrioGrouped
import TrioPath
namespace Short2755.Primary.Trio.Track
open ShrincsGolfCandidate.CodeW Windows Credit Coverage Finset RootIndividual
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open _root_.Short2755.Primary.Trio.Joint
open scoped Classical
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
abbrev Token := Fin 2049 × Fin 2
abbrev Tape := ℕ → Option Token
def edge (v : Path) (n : ℕ) : Token :=
 (⟨Joint.read v n%2049, Nat.mod_lt _ (by decide)⟩,
  ⟨Joint.read v (n+1)%2, Nat.mod_lt _ (by decide)⟩)
structure Pack where
 rest : ℕ
 pos : 0 < rest
 marks : List Mark
def scan (f : Tape) (start gap : ℕ) : ℕ → Pack
 | 0 => ⟨2^gap,by positivity,[]⟩
 | k+1 => match f start with
   | none => scan f (start+1) (gap+1) k
   | some a =>
     let p := scan f (start+1) 0 k
     ⟨p.rest,p.pos,⟨gap,a.1,a.2⟩::p.marks⟩
theorem span (f : Tape) (start gap k : ℕ) :
  size (scan f start gap k).rest (scan f start gap k).marks = 2^(gap+k) := by
 induction k generalizing start gap with
 | zero => rfl
 | succ k ih =>
   cases e : f start with
   | none =>
     simp only [scan,e]
     rw [ih,show gap+1+k=gap+(k+1) by omega]
   | some a =>
     simp only [scan,e,Joint.size,Mark.L]
     rw [ih,zero_add,pow_add,pow_succ]
     ring
def pattern (x : Phys) (same : Bool) (f : Tape) : Pattern :=
 ⟨x.1,same,(scan f 0 0 44).marks,(scan f 0 0 44).rest,(scan f 0 0 44).pos,span f 0 0 44⟩
end
end Short2755.Primary.Trio.Track
