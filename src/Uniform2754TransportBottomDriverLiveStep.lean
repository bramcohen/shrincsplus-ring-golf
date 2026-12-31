import Uniform2754TransportBottomDriverLiveBound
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
def charged (i : Fin n) (j : Ω) := feeAt w a u (B i j (Fin.last i.val))
local notation "C" => charged w a u draw pg g c δ L init (n:=n)
variable (x : ℚ)
structure CausalStep (i : Fin n) (p r : Frame Ω) where
  predict : Segment i sz K → ℚ
  nn : ∀ y, 0 ≤ predict y
  earlier : ∀ j, p.surv j = predict (B i j)
  input : Ω → ℚ
  output : Ω → ℚ
  spare : ∀ j, (C i j = 0 ∧ U i j = 0) ∨ (input j = 0 ∧ output j = 0)
  low : ∀ j, input j ≤ floorQ
  both : ∀ j, input j + output j ≤ x
  account : (μ).ev r.alarm - (μ).ev p.alarm ≤ (μ).ev (fun j => C i j + input j)
  drop : (μ).ev (fun j => p.surv j - r.surv j - p.surv j * M i j) ≤
    (μ).ev (fun j => p.surv j * output j)

end
end Uniform2754.Compiler.Tape
