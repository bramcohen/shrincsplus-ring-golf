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
theorem condition_cost (e : Ledger) (hx : Menu.c ≤ x) (safe : pg.Safe L)
    (lo : floorQ ≤ x) (hi : x ≤ 1) : (μ).ev Amt ≤ cost x n := by
  apply (liveHistory w a u draw pg g c δ L init x A1 F1 hx safe e).pay lo hi
  intro j
  change _ ≤ (e.frame n).alarm j + (1 - (e.frame n).surv j)
  unfold amount
  rw [add_comm]
  refine add_le_add (e.pay j) ?_
  unfold flag
  split
  · rename_i h
    rcases h with h|⟨i,h⟩
    · rw [e.covered j h,sub_zero]
    rw [e.hit i j h,sub_zero]
  exact sub_nonneg.mpr ((e.frame n).interval j).2

def shown (t : Tape n) (y : State) :=
  let z := {y.core with otherBad := false}
  (if A1 t y ∨ ((R) t).hit z then (1:ℝ≥0∞) else 0) +
    (((R) t).fee z + ENNReal.ofReal (F1 t y:ℝ))
local notation "Shown" => shown w a u draw pg g c A1 F1
theorem shown_cost (e : Ledger) (hx : Menu.c ≤ x) (safe : pg.Safe L)
    (lo : floorQ ≤ x) (hi : x ≤ 1) :
    avg (fair n) (fun t => expectedValue (P t) (Shown t)) ≤ ENNReal.ofReal (cost x n:ℝ) := by
  have hn (p : Prop) : 0 ≤ flag p := by unfold flag; split <;> decide
  have paid (j : Ω) : 0 ≤ Billed j := sum_nonneg fun i _ =>
    (priceCaps w a u draw pg g c δ L init i j).1
  have nn (j : Ω) : 0 ≤ Amt j := add_nonneg (hn _) (add_nonneg (paid j) (e.nn _ _))
  have he (j : Ω) : Shown j.1 (Y j).2 = ENNReal.ofReal (Amt j:ℝ) := by
    unfold amount shown
    rw [Rat.cast_add,Rat.cast_add,ENNReal.ofReal_add (Rat.cast_nonneg.mpr (hn _))
        (Rat.cast_nonneg.mpr (add_nonneg (paid j) (e.nn _ _)) |>.trans_eq (Rat.cast_add _ _)),
      ENNReal.ofReal_add (Rat.cast_nonneg.mpr (paid j)) (Rat.cast_nonneg.mpr (e.nn _ _)),
      paidAt_eq]
    simp only [flag,hitAt_iff]
    split <;> simp
  have eq := Mixed.exact_law (fair n) P S (fun p => Shown p.1 p.2)
  refine eq.le.trans ?_
  change avg μ (fun j => Shown j.1 (Y j).2) ≤ _
  simp only [he]
  rw [avg_nonneg _ _ nn]
  exact ENNReal.ofReal_le_ofReal (Rat.cast_le.mpr
    (condition_cost w a u draw pg g c δ L init x A1 F1 e hx safe lo hi))
#print axioms shown_cost
end
end Uniform2754.Compiler.Tape
