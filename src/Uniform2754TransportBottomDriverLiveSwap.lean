import Uniform2754TransportBottomDriverLivePrefix
import Uniform2754TransportBottomDriverMiddleReadout
import Uniform2754TransportBottomDriverTapePrice
namespace Uniform2754.Compiler.Tape
noncomputable section
open ShrincsGolf
open Uniform2754.Menu (Answer Label)
open Uniform2754.Menu.Transport (original)
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open scoped Classical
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
open Channel.Live OracleComp OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899.R97 (run)
open scoped ENNReal
theorem wraps_agree (i : Fin n) (v : Answer) :
    Agrees (wrapped w a u draw g (Function.update d i v) c) (wrapped w a u draw g d c) i.val := by
  have eq (h : History sz) (lt : h.length < i.val) :
      routed w a u draw g (Function.update d i v) h = routed w a u draw g d h := by
    have hn := lt.trans i.isLt
    have ne : (⟨h.length,hn⟩ : Fin n) ≠ i := fun e => (Nat.ne_of_lt lt) (congrArg Fin.val e)
    funext q y z
    simp only [routed,dif_pos hn,Function.update_of_ne ne]
  exact ⟨fun _ _ => rfl,fun _ _ => rfl,fun h hh => by simp only [wrapped,eq h hh],
    fun h hh => by simp only [wrapped,eq h hh]⟩

def startRun (L : ℕ) (s : State) :=
  run δ ((wrapped w a u draw g d c).project (original (w.build a u)) pg [] (fun _ => false)).player n L s

def before (i : Fin n) (f : CoreState) (k : Fin (i.val+1)) :=
  rebuilt w a u pg (wrapped w a u draw g d c) f n ⟨k.val,k.isLt.trans_le i.isLt⟩

theorem payment (L : ℕ) (s : State) (safe : pg.Safe L) (i : Fin n)
    (F : (Fin (i.val+1) → Snapshot sz K) → ℝ≥0∞) :
    expectedValue (startRun w a u draw pg g d c δ L s) (fun y => F (before w a u draw pg g d c i y.core)) =
      pay δ (wrapped w a u draw g d c) (original (w.build a u)) frame pg [] (fun _ => false)
        n L i.val s (fun l => F (fun k => l[k.val]?)) := by
  unfold startRun pay EV
  apply congrEV
  intro y _
  apply congrArg F
  funext k
  rw [public_prefix]
  exact states_eq _ _ pg (i.val+1) L safe k

theorem before_same (L : ℕ) (s : State) (safe : pg.Safe L) (i : Fin n) (v : Answer)
    (F : (Fin (i.val+1) → Snapshot sz K) → ℝ≥0∞) :
    let t := Function.update d i v
    expectedValue (startRun w a u draw pg g t c δ L s) (fun y => F (before w a u draw pg g t c i y.core)) =
      expectedValue (startRun w a u draw pg g d c δ L s) (fun y => F (before w a u draw pg g d c i y.core)) := by
  intro t
  rw [payment _ _ _ _ _ _ _ _ _ _ _ safe,payment _ _ _ _ _ _ _ _ _ _ _ safe]
  exact pay_same _ _ _ _ _ _ _ _ _ _ _ _ _ _ (wraps_agree w a u draw g d c i v) i.isLt
    (by simp) safe
end
noncomputable section
open ShrincsGolf
open Uniform2754.Menu (Answer Label)
open Uniform2754.Menu.Transport (original)
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open scoped Classical
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000
set_option exponentiation.threshold 550
variable {sz : Sizes} {K A D : Type} {n : ℕ}

variable (w : Layout K) (a : K → Accepted) (u : Setup K A)
    (draw : Layout.Output K → Label → Menu.Extra) (s : Service sz (K × Coord))
    (pg : Raw sz Bool) (g : Gate sz (K × Coord)) (d : Tape n)
open Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29.External.Stopped.Reader
open Short2755 Short2755.Primary
open Windows RateAudit Counter92 Finset
open scoped ENNReal
def singleDraw : Law Menu.Answer := ⟨fun _ => (2^256:ℚ)⁻¹,fun _ => by positivity,by
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    norm_num⟩

theorem average_swap (i : Fin n) (f : Tape n → ℝ≥0∞) :
    avg (fair n) f = avg (fair n) (fun t => avg singleDraw (fun z => f (Function.update t i z))) := by
  have h : avg (fair n) f = avg (fair n) (fun t => avg singleDraw (fun _ => f t)) := by
    simp only [avg_const]
  rw [h]
  let F := fun p : Tape n × Menu.Answer => f p.1 * ENNReal.ofReal (singleDraw.wt p.2 : ℝ) *
    ENNReal.ofReal ((fair n).wt p.1 : ℝ)
  have e := Equiv.sum_comp (show Tape n × Menu.Answer ≃ Tape n × Menu.Answer from
      ⟨swap i,swap i,undo i,undo i⟩) F
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at e
  simp only [avg,sum_mul]
  exact e.symm

theorem average_flag (q : Query) :
    avg singleDraw (fun z => ENNReal.ofReal (flag (protectedHit w a q z):ℝ)) ≤
      ENNReal.ofReal (Menu.m:ℝ) := by
  rw [avg_nonneg _ _ (by intro i; unfold flag; split <;> decide)]
  apply ENNReal.ofReal_le_ofReal
  apply Rat.cast_le.mpr
  have h := raw_flag w a q
  rw [div_eq_mul_inv,mul_comm,mul_sum] at h
  exact h
end
noncomputable section
open ShrincsGolf
open Uniform2754.Menu (Answer Label)
open Uniform2754.Menu.Transport (original)
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open scoped Classical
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
open Short2755.Primary.RootGame.Alias29.External.Stopped.Reader
open OracleComp OracleComp.EvalDist Finset
open scoped ENNReal
abbrev Segment (i : Fin n) (sz : Sizes) (K : Type) := Fin (i.val+1) → Snapshot sz K
variable (L : ℕ) (init : State) (i : Fin n)
def liveAvg (F : Segment i sz K → Answer → ℝ≥0∞) :=
  avg (fair n) (fun t => expectedValue (startRun w a u draw pg g t c δ L init) fun y =>
    F (before w a u draw pg g t c i y.core) (t i))
theorem live_swap (safe : pg.Safe L) (F : Segment i sz K → Answer → ℝ≥0∞) :
    liveAvg w a u draw pg g c δ L init i F =
    liveAvg w a u draw pg g c δ L init i (fun p _ => avg singleDraw (F p)) := by
  unfold liveAvg
  rw [average_swap i]
  apply congrArg (avg (fair n))
  funext t
  rw [← avg_ev singleDraw (startRun w a u draw pg g t c δ L init) (fun z y => F (before w a u draw pg g t c i y.core) z)]
  apply congrArg (avg singleDraw)
  funext z
  simp only [Function.update_self]
  exact before_same w a u draw pg g t c δ L init safe i z (fun p => F p z)

def target (p : Segment i sz K) :=
  (p (Fin.last i.val)).bind (observation w a u g)
def struck (p : Segment i sz K) (z : Answer) :=
  ∃ q, target w a u g i p = some q ∧ protectedHit w a q z
def outLimit (p : Segment i sz K) :=
  if (target w a u g i p).isSome then ENNReal.ofReal (Menu.m : ℝ) else 0
theorem one_rate (W : ℝ≥0∞) (p : Segment i sz K) :
    avg singleDraw (fun z => W * ENNReal.ofReal (flag (struck w a u g i p z):ℝ)) ≤
      W * outLimit w a u g i p := by
  have h (f : Answer → ℝ≥0∞) : avg singleDraw (fun z => W * f z) = W * avg singleDraw f := by
    simp only [avg,mul_assoc,mul_sum]
  rw [h]
  apply mul_le_mul' le_rfl
  cases e : target w a u g i p with
  | none => simp [outLimit,struck,e,flag,avg_const]
  | some q =>
    simp only [struck,e,Option.some.injEq,exists_eq_left',outLimit,Option.isSome_some,if_true]
    exact average_flag w a q
theorem live_rate (safe : pg.Safe L) (W : Segment i sz K → ℝ≥0∞) :
    liveAvg w a u draw pg g c δ L init i
      (fun p z => W p * ENNReal.ofReal (flag (struck w a u g i p z):ℝ)) ≤
    liveAvg w a u draw pg g c δ L init i (fun p _ => W p * outLimit w a u g i p) := by
  rw [live_swap w a u draw pg g c δ L init i safe]
  apply avg_mono
  intro t
  apply expectedValue_mono
  intro y
  exact one_rate _ _ _ _ _ _ _
end
end Uniform2754.Compiler.Tape
