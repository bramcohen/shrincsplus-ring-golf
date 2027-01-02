import Uniform2754TransportBottomDriverRegion
import Uniform2754TransportBottomDriverRecoveredStates
import Uniform2754TransportBottomDriverVisible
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
abbrev Snapshot (sz : Sizes) (K : Type) := Option (RunState sz (K × Coord))
def feeAt : Snapshot sz K → ℚ
  | none => 0
  | some z => if (w.firstOperand (w.build a u).excluded z.2 (request z.1)).isSome
      then Menu.Transport.Probe.ceiling else 0

def outputAt (i : Fin n) : Snapshot sz K → Prop
  | none => False
  | some z => ∃ q, observation w a u g z = some q ∧ protectedHit w a q (d i)

theorem fee_eq (i : Fin n) :
    debit w a u draw s pg g d i.val =
      feeAt w a u (observe (walk w a u draw s pg g d i.val)) := by
  unfold debit Action.rent Menu.Transport.Probe.rent
  have he : Action.live w (w.build a u).excluded (action w a u draw s pg g d i.val)
      (original (w.build a u)) ↔ (w.firstOperand (w.build a u).excluded (walk w a u draw s pg g d i.val).2
      (request (walk w a u draw s pg g d i.val).1)).isSome := Iff.rfl
  rw [if_congr he rfl rfl]
  generalize walk w a u draw s pg g d i.val = z
  rcases z with ⟨⟨t,es⟩,r⟩
  cases t with
  | done b => exact if_neg (silent w _ r)
  | ask | sign => rfl

theorem output_eq (i : Fin n) :
    strike w a u draw s pg g d i ↔
      outputAt w a u g d i (observe (walk w a u draw s pg g d i.val)) := by
  unfold strike
  generalize walk w a u draw s pg g d i.val = z
  rcases z with ⟨⟨t,es⟩,r⟩
  cases t with
  | done b => simp [observation,observe,outputAt]
  | ask | sign => rfl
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
def rebuilt (f : CoreState) (n : ℕ) :=
  states (original (w.build a u))
    (c.responding frame (fun z => digestAt f z.1 z.2) (signedAt f)) pg n
theorem replay_fees (L : ℕ) (safe : pg.Safe L) (b : CoreState) (ok : TInv δ r T b)
    (source : install w a u draw (taped s g d) = c.responding frame T (opening δ r T)) :
    let f := c.ending δ r T (original (w.build a u)) pg [] (fun _ => false) n L b
    let reads := rebuilt w a u pg c f n
    (∑ i : Fin n, debit w a u draw s pg g d i.val) = (∑ i, feeAt w a u (reads i)) ∧
    survival w a u draw s pg g d n = flag (∀ i, ¬outputAt w a u g d i (reads i)) := by
  have eq := c.states_from_terminal δ r T (original (w.build a u)) pg n L safe b ok
  dsimp only at eq ⊢
  unfold rebuilt
  rw [eq,← source]
  constructor
  · exact Finset.sum_congr rfl (fun i _ => fee_eq w a u draw s pg g d i)
  · unfold survival
    apply congrArg flag
    apply propext
    constructor
    · intro h i
      exact mt (output_eq w a u draw s pg g d i).mpr (h i i.isLt)
    · intro h i _
      exact mt (output_eq w a u draw s pg g d i).mp (h i)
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
open Short2755.Primary.RootGame.Counter92 (Salt)
def routed (es : History sz) (q : Query) (v : View (K × Coord)) (answer : BitVec 256) :=
  resolver w a u draw v q (if h : es.length < n then
    if g es q v then BitVec.ofFin (d ⟨es.length,h⟩) else answer
    else answer)
def wrapped : Channel sz (K × Coord) where
  grant es m := closure (fun i => publicSet c.grant es i || c.grant es m i)
  payload := c.payload
  fiber es q v o := routed w a u draw g d es q v (c.fiber es q v o)
  other es q v := routed w a u draw g d es q v (c.other es q v)
theorem source_wrapped (decode : Query → Option (Salt × Message)) :
    install w a u draw (taped (c.responding decode T (opening δ r T)) g d) =
      (wrapped w a u draw g d c).responding decode T (opening δ r T) := by
  let aux (es : History sz) (q : Query) (v : View (K × Coord)) :=
    routed w a u draw g d es q v (c.selected T es q v (decode q))
  let other := wrapped w a u draw g d c
  change Service.mk other.grant (fun es m v => other.payload es m v (opening δ r T m)) aux =
    Service.mk other.grant (fun es m v => other.payload es m v (opening δ r T m))
      (fun es q v => other.selected T es q v (decode q))
  apply congrArg
  funext es q v
  unfold aux
  cases decode q <;> rfl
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
open Short2755.Primary.RootGame.Alias29.External.Stopped
open scoped ENNReal
def middleReward : Reader.Reward Message _root_.Alias29.Digest.Answer where
  hit f := ∃ i, outputAt w a u g d i (rebuilt w a u pg (wrapped w a u draw g d c) f n i)
  fee f := ENNReal.ofReal ((∑ i : Fin n,
    feeAt w a u (rebuilt w a u pg (wrapped w a u draw g d c) f n i)) : ℚ)

theorem middle_eq (L : ℕ) (safe : pg.Safe L) (b : CoreState) (ok : TInv δ r T b) :
    let f := (wrapped w a u draw g d c).ending δ r T (original (w.build a u)) pg [] (fun _ => false) n L b
    let z := { f with otherBad := false }
    let R := middleReward w a u draw pg g d c
    let svc := c.responding frame T (opening δ r T)
    (R.hit z ↔ ∃ i, strike w a u draw svc pg g d i) ∧
    R.fee z = ENNReal.ofReal ((∑ i : Fin n, debit w a u draw svc pg g d i.val) : ℚ) := by
  let f := (wrapped w a u draw g d c).ending δ r T (original (w.build a u)) pg [] (fun _ => false) n L b
  let svc := c.responding frame T (opening δ r T)
  have h := replay_fees w a u draw svc pg g d (wrapped w a u draw g d c) δ r T L safe b ok
    (source_wrapped w a u draw g d c δ r T frame)
  let reads := rebuilt w a u pg (wrapped w a u draw g d c) f n
  have eq : survival w a u draw svc pg g d n = flag (∀ i, ¬outputAt w a u g d i (reads i)) := h.2
  constructor
  · change (∃ i, outputAt w a u g d i (reads i)) ↔ ∃ i, strike w a u draw svc pg g d i
    have he : (∀ i, ¬strike w a u draw svc pg g d i) ↔ (∀ i, ¬outputAt w a u g d i (reads i)) := by
      unfold survival flag at eq
      simp only [show ∀ i : Fin n, i.val < n from fun i => i.isLt, true_implies] at eq
      split at eq <;> split at eq <;> simp_all only [iff_self,not_false_eq_true,one_ne_zero,zero_ne_one]
    simpa only [not_forall,not_not] using he.not.symm
  · exact congrArg (fun y : ℚ => ENNReal.ofReal y) h.1.symm
end
end Uniform2754.Compiler.Tape
