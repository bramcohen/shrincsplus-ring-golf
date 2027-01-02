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
section
section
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
end

variable {sz : Sizes} {D : Type}

open _root_.Uniform2754.Compiler.Tape.Outer
open _root_.Uniform2754.Menu.Transport (Table original)
open _root_.Uniform2754.Menu.Transport.QueueSite (Coord Accepted)
open _root_.Uniform2754.Menu.Transport.QueueSite.Layout
open _root_.Uniform2754.Compiler.Tape (gate)
set_option backward.isDefEq.respectTransparency false

open _root_.Uniform2754.Compiler.Tape (MiddleBlock)

theorem player_price (A : FibTab → Driver) (q : ℕ)
    (dec : BitVec 256 → Option Answer) (δ : Dig) (r : Starts) {f : Failures} (h : usable f) (t : Carry)
    (publicView : PublicPlayer A) :
    (expectedValue (SF dec) fun fib => expectedValue (ST dec) fun H =>
      ENNReal.ofReal (debit δ r q h t A fib H:ℝ)) ≤
      ENNReal.ofReal (((q:ℚ)*(1/2^272):ℚ):ℝ) := by
  obtain ⟨sz,D,c,p,v,pg,e⟩ := publicView
  rw [e]
  exact actual_price c p v pg dec δ r q h t
end

variable {sz : Sizes} {D : Type}

open _root_.Uniform2754.Compiler.Tape.Outer
open _root_.Uniform2754.Menu.Transport (Table original)
open _root_.Uniform2754.Menu.Transport.QueueSite (Coord Accepted)
open _root_.Uniform2754.Menu.Transport.QueueSite.Layout
open _root_.Uniform2754.Compiler.Tape (gate)
set_option backward.isDefEq.respectTransparency false

open _root_.Uniform2754.Compiler.Tape
open Stopped.Reader
variable {E : Type} [Fintype E] (ξ : Law E) (dec : E → BitVec 256 → Option Answer)
def fibLaw : Law (E × FibTab) :=
  let p := fun e => SF (dec e)
  let s := fun e => Mixed.fixedSample (p e)
  _root_.Uniform2754.Compiler.Tape.Outer.project (Mixed.law ξ p s) (Mixed.event p s)
theorem fib_avg (f : E × FibTab → ℝ≥0∞) :
    avg (fibLaw ξ dec) f = avg ξ (fun e => expectedValue (SF (dec e)) (fun fib => f (e,fib))) := by
  unfold fibLaw
  rw [project_avg]
  exact (Mixed.exact_law ξ _ _ f).symm
theorem swap_draw {A B : Type} (p : ProbComp A) (u : ProbComp B) (f : A → B → ℝ≥0∞) :
    expectedValue p (fun a => expectedValue u (f a)) =
    expectedValue u (fun b => expectedValue p (fun a => f a b)) := by
  have e := real_ev (evalSPMF_bind_bind_swap p u (fun x y => pure (x,y))) (fun z => f z.1 z.2)
  simpa only [expectedValue_bind,expectedValue_pure] using e
def freshScenes (x : E → Scene) (j : E × FibTab) := attach (x j.1) j.2
variable (x : E → Scene)
def salts (s : Scene) := tab (fun (_ : Message) => (config s.game).r0Dist)
theorem draw_avg (law : ∀ e, (x e).dist = decodeLaw (dec e))
    (f : InputAt (E × FibTab) → ℝ≥0∞) :
    avg (draws (fibLaw ξ dec) (freshScenes x)) f =
      avg ξ fun e => expectedValue (salts (x e)) fun r =>
        expectedValue (SF (dec e)) fun fib => expectedValue (ST (dec e)) fun H => f ((e,fib),r,H) := by
  rw [draws,inputs_avg,fib_avg]
  apply congrArg (avg ξ)
  funext e
  simp only [freshScenes,attach,Scene.supply,law]
  exact swap_draw _ _ (fun fib r => expectedValue (ST (dec e)) fun H => f ((e,fib),r,H))
end Fresh
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754
