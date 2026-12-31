import BlockKernel
namespace Short2755.Primary.Trio.Track.Block
open ShrincsGolfCandidate.CodeW Windows Credit Coverage Finset RootIndividual
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open _root_.Short2755.Primary.Trio.Joint
open scoped Classical
noncomputable section
set_option maxHeartbeats 5000000
attribute [local irreducible] lowPos other Rank.endpoint pos Rank.digit
def gratis (x : Phys) (v : Path) (r d : ℕ) :=
 pos 16 (tag v 0) r (d+1) = Rank.endpoint 16 (liftPath x) r d ∨
 (r=13 ∧ d=1 ∧ lowPos v%256=other x%256)
def sends (x : Phys) (v : Path) (r d : ℕ) :=
 Rank.endpoint 16 v r d = Rank.endpoint 16 (liftPath x) r d
def topDigit (s : Index) (d : ℕ) := univ.sup (fun a : Word => digit s a d + 1)
def power (x : Phys) (v : Path) (r d : ℕ) (s : Index) (w : Word) : ℕ :=
 if gratis x v r d then topDigit s d else if sends x v r d then digit s w d+1 else 0
variable {q : ℕ} (x : Phys) (B : Fin q → Path)
def row (s : Index) : ℕ := if s.val=1 then 2 else if s.val=2 then 1 else s.val
abbrev Vec := Fin 4 → ℕ
def requirement (s : Index) (a : Word) : Vec :=
 fun d => if d.val < width 16 (row s) then digit s a d+1 else 0
def grant (v : Path) (s : Index) (w : Word) : Vec :=
 fun d => if d.val < width 16 (row s) then power x v (row s) d s w else 0
def vectorMax {J : Type} [Fintype J] (f : J → Vec) : Vec :=
 fun d => univ.sup fun j => f j d
end
end Short2755.Primary.Trio.Track.Block
