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
theorem priceCaps (i : Fin n) (j : Ω) :
    0 ≤ C i j ∧ C i j ≤ floorQ ∧ C i j + U i j ≤ Menu.c := by
  have lo := div_nonneg Menu.exact_limits.1 (sub_pos.mpr Menu.exact_limits.2.1).le
  have cap : U i j ≤ Menu.m := by
    unfold top
    split
    · exact le_rfl
    exact Menu.exact_limits.1
  have h : 0 ≤ C i j ∧ C i j ≤ Menu.Transport.Probe.ceiling := by
    unfold charged feeAt
    split
    · exact ⟨le_rfl,lo⟩
    split
    · exact ⟨lo,le_rfl⟩
    exact ⟨le_rfl,lo⟩
  exact ⟨h.1,h.2.trans Menu.exact_limits.2.2.1,(add_le_add h.2 cap).trans Menu.exact_limits.2.2.2.1⟩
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

def causal_step (safe : pg.Safe L) (hx : Menu.c ≤ x) (i : Fin n) (p r : Frame Ω)
    (a1 : CausalStep w a u draw pg g c δ L init x i p r) :
    Step μ x p r where
  g j := C i j + a1.input j
  h j := U i j + a1.output j
  guesses := a1.account
  hidden j := by
    rcases a1.spare j with h|h
    · rw [h.1,zero_add]; exact a1.low j
    rw [h.1,add_zero]; exact (priceCaps w a u draw pg g c δ L init i j).2.1
  total j := by
    rcases a1.spare j with h|h
    · rw [h.1,h.2,zero_add,zero_add]; exact a1.both j
    rw [h.1,h.2,add_zero,add_zero]
    exact (priceCaps w a u draw pg g c δ L init i j).2.2.trans hx
  outputs := by
    have h := a1.drop
    rw [RootGame.sub,RootGame.sub] at h
    simp only [mul_add,RootGame.add]
    refine (sub_le_iff_le_add'.mp h).trans (add_le_add ?_ le_rfl)
    simp only [a1.earlier]
    exact fixed_rate w a u draw pg g c δ L init safe i a1.predict a1.nn
#print axioms causal_step
end
end Uniform2754.Compiler.Tape
