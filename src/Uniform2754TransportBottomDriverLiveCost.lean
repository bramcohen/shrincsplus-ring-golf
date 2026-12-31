import Uniform2754TransportBottomDriverLiveLedger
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
local notation "P" => games w a u draw pg g c δ L init (n:=n)
local notation "S" => (fun t => Mixed.fixedSample (P t))
local notation "Ω" => Point w a u draw pg g c δ L init (n:=n)
local notation "μ" => rowLaw w a u draw pg g c δ L init (n:=n)
local notation "B" => segmentAt w a u draw pg g c δ L init (n:=n)
local notation "M" => marked w a u draw pg g c δ L init (n:=n)
local notation "U" => top w a u draw pg g c δ L init (n:=n)

open Short2755.Primary.RootGame.Alias29.External.Stopped
local notation "C" => charged w a u draw pg g c δ L init (n:=n)
local notation "Y" => trace w a u draw pg g c δ L init (n:=n)
local notation "R" => fun t : Tape n => middleReward w a u draw pg g t c

variable (x : ℚ) (A1 : Tape n → State → Prop) (F1 : Tape n → State → ℚ)
local notation "H" => hitAt w a u draw pg g c δ L init (n:=n)
local notation "Billed" => paidAt w a u draw pg g c δ L init (n:=n)
def amount (j : Ω) := flag (A1 j.1 (Y j).2 ∨ H j) + (Billed j + F1 j.1 (Y j).2)
local notation "Amt" => amount w a u draw pg g c δ L init A1 F1
local notation "Ledger" => LiveData w a u draw pg g c δ L init x A1 F1

def shown (t : Tape n) (y : State) :=
  let z := {y.core with otherBad := false}
  (if A1 t y ∨ ((R) t).hit z then (1:ℝ≥0∞) else 0) +
    (((R) t).fee z + ENNReal.ofReal (F1 t y:ℝ))
local notation "Shown" => shown w a u draw pg g c A1 F1
end
end Uniform2754.Compiler.Tape
