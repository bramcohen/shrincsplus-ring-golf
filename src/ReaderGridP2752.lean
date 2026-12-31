import ReaderPlace2752
import ReaderSignal2752

/-! Shared support for the population reader path. -/

set_option autoImplicit false
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
open Alias29.U2752.Coupled (Adaptive destFull dest_fresh dest_same Cells exchange sum_transfer)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeter (ActionRate actionTable2752 actionTable2752_valid)
open ShrincsGolf ShrincsGolfCandidate.S2795.Wire
open Uniform2754.Menu (Answer Label)
open Uniform2754.Menu.Transport (original)
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000
set_option exponentiation.threshold 550
open Channel
open Short2755.Primary.RootGame.Alias29.External.Projection (frame frame_eq msg words)
open _root_.Alias29.TableRun
open Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29.External.Stopped.Reader
open Short2755 Short2755.Primary
open Windows RateAudit Counter92 Finset
open OracleComp OracleComp.EvalDist
open scoped ENNReal
open Channel.Live

open _root_.Alias29.Contest
open Alias29.U2752.PlayerPath (hits hitPairs pair_count)





variable {sz : Sizes} {K : Type}

section gridP
variable {V : Type} {Ω : Type} {N : ℕ} (Δω : Ω → Deep sz K) (dω : Ω → Tp N)
  (tω : Ω → Raw sz Bool) (xω : Ω → K × Coord → Label)
  (G : Ω → Fin (2^128) → Fin (2^128) → ReaderGateP sz K V)

def gridDestP (ω : Ω) (a s : Fin (2^128)) : Hash :=
  destS (schema (Δω ω)) (N0 (Δω ω) (N1 (G ω a s).fams)) (tω ω) (xω ω) (key a s) (G ω a s).T (dω ω)

def gridServiceP (ω : Ω) : Service sz (K × Coord) := (schema (Δω ω)).service (dω ω)

def gridIEP (ω : Ω) (a s : Fin (2^128)) : ℕ → Prop :=
  InputEvent (Δω ω) (xω ω) (tω ω) (dω ω) (OtherEvent (G ω a s).fams (Δω ω) (xω ω) (tω ω) (dω ω))

theorem coupled_gridP (pg : Programs sz) (hΔ : ∀ ω a s, (G ω a s).Δ = Δω ω)
    (hk : ∀ ω a s, (G ω a s).sk = key a s) (ω : Ω) (a s : Fin (2^128)) :
    Coupled pg (key a s) (gridDestP Δω dω tω xω G ω a s) (gridServiceP Δω dω ω) (tω ω) (xω ω)
      (gridIEP Δω dω tω xω G ω a s) N := by
  have c := coupledFour2752_place (G ω a s) (xω ω) (tω ω) (dω ω) pg
  rw [hΔ ω a s, hk ω a s] at c
  exact c

end gridP

#print axioms coupled_gridP
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
