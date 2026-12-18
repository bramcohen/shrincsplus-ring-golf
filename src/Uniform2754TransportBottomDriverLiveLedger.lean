import Uniform2754TransportBottomDriverLiveStep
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

def hitAt (j : Ω) := ∃ i, M i j = 1
theorem hitAt_iff (j : Ω) :
    hitAt w a u draw pg g c δ L init j ↔
    ((R) j.1).hit { (Y j).2.core with otherBad := false } := by
  unfold hitAt
  change (∃ i, M i j = 1) ↔
    ∃ i, outputAt w a u g j.1 i (B i j (Fin.last i.val))
  apply exists_congr
  intro i
  unfold marked flag struck target
  cases B i j (Fin.last i.val) <;> simp [outputAt]

def paidAt (j : Ω) := ∑ i : Fin n, C i j

theorem paidAt_eq (j : Ω) :
    ENNReal.ofReal (paidAt w a u draw pg g c δ L init j:ℝ) =
      ((R) j.1).fee { (Y j).2.core with otherBad := false } := rfl

variable (x : ℚ) (A1 : Tape n → State → Prop) (F1 : Tape n → State → ℚ)
structure LiveData where
  frame : ℕ → Frame Ω
  initial : (μ).ev (frame 0).alarm = 0
  clear : (μ).ev (frame 0).surv = 1
  next : ∀ i : Fin n, CausalStep w a u draw pg g c δ L init x i (frame i.val) (frame (i.val+1))
  pay : ∀ j, paidAt w a u draw pg g c δ L init j + F1 j.1 (Y j).2 ≤ (frame n).alarm j
  covered : ∀ j, A1 j.1 (Y j).2 → (frame n).surv j = 0
  hit : ∀ i j, M i j = 1 → (frame n).surv j = 0
  nn : ∀ t y, 0 ≤ F1 t y

def liveHistory (hx : Menu.c ≤ x) (safe : pg.Safe L)
    (e : LiveData w a u draw pg g c δ L init x A1 F1 (n:=n)) :
    Short2755.Primary.RootGame.Alias29.External.Stopped.History μ x n :=
  ⟨e.frame,e.initial,e.clear,fun i hi => causal_step w a u draw pg g c δ L init x safe hx
    ⟨i,hi⟩ _ _ (e.next ⟨i,hi⟩)⟩

#print axioms hitAt_iff
#print axioms liveHistory
end
end Uniform2754.Compiler.Tape
