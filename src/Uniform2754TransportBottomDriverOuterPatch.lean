import Uniform2754TransportBottomDriverOuterPublic
namespace Short2755.Primary.RootGame.Alias29.External.Strong2754
open Windows RateAudit Finset Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000
open Census Batch ShrincsGolfCandidate.CodeW
open _root_.Short2755.Primary.Grid.Join.Measure
open _root_.Alias29.U2754.Digest (Answer Carry Ticket Place odds oneDraw exactDraw)
open CellChoice.Build
open KeyTail
open Distinct Reentry Reentry.Ledger2754 Coverage Credit Shared Grid.Join.CoverageSplit Moment AllRows Gain CellChoice.Prefix
open Wide.Scan2754 (Input event event_mono collect gathered collect_start atPlace marginal_eq)
open Final2754
open ShrincsGolf (Message)
open Projection
namespace Fresh

open ShrincsGolf
open _root_.Uniform2754.Compiler
open _root_.Uniform2754.Menu (Label)
attribute [local irreducible] msg frame tab
variable {sz : Sizes} {D : Type}

open _root_.Uniform2754.Compiler.Tape.Outer
open _root_.Uniform2754.Menu.Transport (Table original)
open _root_.Uniform2754.Menu.Transport.QueueSite (Coord Accepted)
open _root_.Uniform2754.Menu.Transport.QueueSite.Layout
open _root_.Uniform2754.Compiler.Tape (gate)
set_option backward.isDefEq.respectTransparency false

def takeAt (z : Option (Salt × Message)) (fib : FibTab) (y : Option Answer) (v : BitVec 256) :=
  match z with
  | some j => fib (j,y)
  | none => v
theorem take_eq (z : Option (Salt × Message)) (i j : FibTab) (s : Salt) (l : Message)
    (e : z = some (s,l)) (y : Option Answer) (v : BitVec 256) (same : i ((s,l),y) = j ((s,l),y)) :
    takeAt z i y v = takeAt z j y v := by rw [e,takeAt,takeAt,same]
def patch (c : Channel sz D) (fib : FibTab) : Channel sz D :=
  {c with fiber := fun es a v y => takeAt (frame a) fib y (c.fiber es a v y)}
theorem patched (c : Channel sz D) : Public (patch c) where
  gr _ _ := rfl
  pl _ _ := rfl
  ot _ _ := rfl
  fb i j s l a e es v y same := take_eq _ i j s l e y _ same
def attach (x : Scene) (fib : FibTab) : Scene :=
  {x with source := fun d y S => patch (x.source d y S) fib}
def PublicPlayer (A : FibTab → Driver) : Prop :=
  ∃ (sz : Sizes) (D : Type) (c : FibTab → Channel sz D) (_ : Public c)
    (x : D → _root_.Uniform2754.Menu.Label) (pg : Raw sz Bool), A = playerOf c x pg
open _root_.Uniform2754.Compiler.Tape (wrapped players)
variable {K B : Type} {n : ℕ}
    (w : _root_.Uniform2754.Menu.Transport.QueueSite.Layout K)
    (a : K → Accepted) (u : Setup K B)
    (draw : Output K → _root_.Uniform2754.Menu.Label → _root_.Uniform2754.Menu.Extra)
    (d : _root_.Uniform2754.Compiler.Tape n) (c : FibTab → Channel sz (K × Coord))
theorem public_wrapped (hc : Public c) :
    Public (fun i => wrapped w a u draw (gate w) d (c i)) where
  gr i j := by simp only [wrapped,hc.gr i j]
  pl i j := hc.pl i j
  ot i j := by simp only [wrapped,hc.ot i j]
  fb i j s l q h es v y he := by simp only [wrapped,hc.fb i j s l q h es v y he]
theorem public_player (hc : Public c) (pg : Raw sz Bool) :
    PublicPlayer (fun i => players w a u draw pg (gate w) (c i) d) :=
  ⟨sz,K × Coord,_,public_wrapped w a u draw d c hc,original (w.build a u),pg,rfl⟩
#print axioms public_player

end Fresh
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754
