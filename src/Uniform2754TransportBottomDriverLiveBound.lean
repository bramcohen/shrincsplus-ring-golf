import Uniform2754TransportBottomDriverLiveLaw
import Uniform2754TransportBottomDriverMiddleReadout
namespace Uniform2754.Compiler.Tape
open ShrincsGolf
open Uniform2754.Menu (Answer Label)
open Uniform2754.Menu.Transport (original)
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000
set_option exponentiation.threshold 550
variable {sz : Sizes} {K A D : Type} {n : ℕ}

variable (w : Layout K) (a : K → Accepted) (u : Setup K A)
    (draw : Layout.Output K → Label → Menu.Extra) (s : Service sz (K × Coord))
    (pg : Raw sz Bool) (g : Gate sz (K × Coord)) (d : Tape n)
open Channel
open Short2755.Primary.RootGame.Alias29.External.Projection (Dig DigTab Starts frame opening)
open _root_.Alias29.TableRun
variable (c : Channel sz (K × Coord)) (δ : Dig) (r : Starts) (T : DigTab)
open Short2755.Primary.RootGame.Alias29.External.Projection (State)
open Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29.External.Stopped.Reader
open Short2755 Short2755.Primary
open Windows RateAudit Counter92 Finset
open OracleComp OracleComp.EvalDist
open scoped ENNReal

variable (L : ℕ) (init : State)
def games (t : Tape n) := startRun w a u draw pg g t c δ L init
local notation "P" => games w a u draw pg g c δ L init (n:=n)
local notation "S" => (fun t => Mixed.fixedSample (P t))
abbrev Point := Mixed.Atom P S
local notation "Ω" => Point w a u draw pg g c δ L init (n:=n)
def rowLaw := Mixed.law (fair n) P S
local notation "μ" => rowLaw w a u draw pg g c δ L init (n:=n)
def trace (j : Ω) := Mixed.event P S j
def segmentAt (i : Fin n) (j : Ω) :=
  let z := trace w a u draw pg g c δ L init j
  before w a u draw pg g z.1 c i z.2.core
local notation "B" => segmentAt w a u draw pg g c δ L init (n:=n)
def marked (i : Fin n) (j : Ω) := flag (struck w a u g i (B i j) (j.1 i))
def top (i : Fin n) (j : Ω) : ℚ :=
  if (target w a u g i (B i j)).isSome then Menu.m else 0
local notation "M" => marked w a u draw pg g c δ L init (n:=n)
local notation "U" => top w a u draw pg g c δ L init (n:=n)

theorem fixed_rate (safe : pg.Safe L) (i : Fin n) (W : Segment i sz K → ℚ)
    (nn : ∀ p, 0 ≤ W p) :
    (μ).ev (fun j => W (B i j) * M i j) ≤ (μ).ev (fun j => W (B i j) * U i j) := by
  have e := live_rate w a u draw pg g c δ L init i safe (fun p => ENNReal.ofReal (W p:ℝ))
  unfold liveAvg at e
  let left := fun z : Tape n × State =>
    W (before w a u draw pg g z.1 c i z.2.core) *
      flag (struck w a u g i (before w a u draw pg g z.1 c i z.2.core) (z.1 i))
  let right := fun z : Tape n × State =>
    W (before w a u draw pg g z.1 c i z.2.core) *
      (if (target w a u g i (before w a u draw pg g z.1 c i z.2.core)).isSome then Menu.m else 0)
  have l (z) : 0 ≤ left z := mul_nonneg (nn _) (by unfold flag; split <;> decide)
  have h (z) : 0 ≤ right z := mul_nonneg (nn _) (by split; exact Menu.exact_limits.1; exact le_rfl)
  have move (f : Tape n × State → ℚ) (nf : ∀ z, 0 ≤ f z) :
      avg (fair n) (fun t => expectedValue (P t) (fun y => ENNReal.ofReal (f (t,y) : ℝ))) =
        ENNReal.ofReal ((μ).ev (fun j => f (Mixed.event P S j)) : ℝ) := by
    exact (Mixed.exact_law (fair n) P S (fun z => ENNReal.ofReal (f z:ℝ))).trans
      (avg_nonneg _ _ (fun j => nf _))
  have cap (o : Option Query) :
      (if o.isSome then ENNReal.ofReal (Menu.m:ℝ) else 0) =
        ENNReal.ofReal ((if o.isSome then Menu.m else 0 : ℚ):ℝ) := by split <;> simp
  have a1 := move left l
  have a2 := move right h
  simp only [left,right,games,Rat.cast_mul,ENNReal.ofReal_mul (Rat.cast_nonneg.mpr (nn _))] at a1 a2
  simp only [outLimit,cap] at e
  have z := a1.symm.le.trans (e.trans a2.le)
  exact Rat.cast_le.mp ((ENNReal.ofReal_le_ofReal_iff (Rat.cast_nonneg.mpr
    (sum_nonneg (fun j _ => mul_nonneg ((μ).pos j) (h _))))).mp z)
#print axioms fixed_rate
end
end Uniform2754.Compiler.Tape
