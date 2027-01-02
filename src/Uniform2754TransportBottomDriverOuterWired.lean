import Uniform2754TransportBottomDriverOuterFib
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

open Stopped.Reader
open _root_.Uniform2754.Compiler.Tape (fair meanOf)
variable {E : Type} [Fintype E] (ξ : Law E) (dec : E → BitVec 256 → Option Answer)
    (x : E → Scene) (Q : ℕ) (a : ∀ y, PhysicalData (freshScenes x) Q y)
theorem residual_bound (law : ∀ e, (x e).dist = decodeLaw (dec e))
    (nn : ∀ y T d, 0 ≤ (a y).fee T d)
    (cap : ℚ) (pos : 0 ≤ cap)
    (pc : ∀ e r T d, (expectedValue (SF (dec e)) fun fib => expectedValue (ST (dec e)) fun H =>
      ENNReal.ofReal ((a ((e,fib),r,H)).fee T d:ℝ)) ≤ ENNReal.ofReal (cap:ℝ)) :
    residualMean (fibLaw ξ dec) (freshScenes x) Q a ≤ cap := by
  suffices h : ENNReal.ofReal (residualMean (fibLaw ξ dec) (freshScenes x) Q a:ℝ) ≤ ENNReal.ofReal (cap:ℝ) from
    Rat.cast_le.mp ((ENNReal.ofReal_le_ofReal_iff (Rat.cast_nonneg.mpr pos)).mp h)
  let b := tablesOf (freshScenes x) Q a
  have mass : ∀ i, (b i).mass = Fintype.card Table := by intro i; simp only [b,tablesOf]
  unfold residualMean
  rw [mean_avg _ b mass _ nn,draw_avg ξ dec x law]
  refine le_trans (avg_mono ξ (b:=fun _ => ENNReal.ofReal (cap:ℝ)) ?_) (avg_const _ _).le
  intro e
  refine le_trans (expectedValue_mono _ (h:=fun _ => ENNReal.ofReal (cap:ℝ)) ?_) (expectedValue_const (by simp) _).le
  intro r
  rw [commute (counting Table) _ _ (fun T fib H =>
    avg (fair (Q-2)) (fun d => _root_.Uniform2754.Compiler.Tape.weighted
      (fun y => (a y).fee) (select b ((e,fib),r,H) T) d))]
  refine le_trans (avg_mono _ (b:=fun _ => ENNReal.ofReal (cap:ℝ)) ?_) (avg_const _ _).le
  intro T
  rw [commute (fair (Q-2)) _ _ (fun d fib H =>
     _root_.Uniform2754.Compiler.Tape.weighted (fun y => (a y).fee) (select b ((e,fib),r,H) T) d)]
  refine le_trans (avg_mono _ (b:=fun _ => ENNReal.ofReal (cap:ℝ)) ?_) (avg_const _ _).le
  intro d
  refine le_trans ?_ (pc e r T d)
  apply expectedValue_mono
  intro fib
  apply expectedValue_mono
  intro H
  unfold select
  split
  · exact le_rfl
  exact bot_le
end

variable {sz : Sizes} {D : Type}

open _root_.Uniform2754.Compiler.Tape.Outer
open _root_.Uniform2754.Menu.Transport (Table original)
open _root_.Uniform2754.Menu.Transport.QueueSite (Coord Accepted)
open _root_.Uniform2754.Menu.Transport.QueueSite.Layout
open _root_.Uniform2754.Compiler.Tape (gate)
set_option backward.isDefEq.respectTransparency false

open Stopped.Reader
open _root_.Uniform2754.Compiler.Tape (fair meanOf)
variable {E : Type} [Fintype E] (ξ : Law E) (dec : E → BitVec 256 → Option Answer)
    (x : E → Scene) (Q : ℕ) (a : ∀ y, PhysicalData (freshScenes x) Q y)

variable {f : Failures} (h : usable f) (t : E → Carry)
def playerAt (e : E) (T : Table) (d : _root_.Uniform2754.Compiler.Tape (Q-2)) (fib : FibTab) :=
  (attach (x e) fib).driver (Q-2) T d
def retry (e : E) (r : Starts) (T : Table) (d : _root_.Uniform2754.Compiler.Tape (Q-2))
    (fib : FibTab) (H : DigTab) :=
  debit (config (x e).game) r (Q-2) h (t e) (playerAt x Q e T d) fib H
theorem residual_paid (law : ∀ e, (x e).dist = decodeLaw (dec e))
    (nn : ∀ y T d, 0 ≤ (a y).fee T d)
    (publicView : ∀ e T d, PublicPlayer (playerAt x Q e T d))
    (other : E → Starts → Table → _root_.Uniform2754.Compiler.Tape (Q-2) → FibTab → DigTab → ℚ)
    (b : ℚ) (pos : 0 ≤ b)
    (rest : ∀ e r T d, (expectedValue (SF (dec e)) fun fib => expectedValue (ST (dec e)) fun H =>
      ENNReal.ofReal (other e r T d fib H : ℝ)) ≤ ENNReal.ofReal (b:ℝ))
    (due : ∀ e r T d, ∀ fib ∈ support (SF (dec e)), ∀ H ∈ support (ST (dec e)),
      (a ((e,fib),r,H)).fee T d ≤ retry x Q h t e r T d fib H + other e r T d fib H) :
    residualMean (fibLaw ξ dec) (freshScenes x) Q a ≤ ((Q-2:ℕ):ℚ)*(1/2^272) + b := by
  apply residual_bound ξ dec x Q a law nn _ (by positivity)
  intro e r T d
  have paid := player_price (playerAt x Q e T d) (Q-2) (dec e) (config (x e).game) r h (t e) (publicView e T d)
  rw [Rat.cast_add,ENNReal.ofReal_add (Rat.cast_nonneg.mpr (by positivity)) (Rat.cast_nonneg.mpr pos)]
  refine le_trans ?_ (add_le_add paid (rest e r T d))
  rw [←expectedValue_add]
  apply expectedValue_mono_of_support
  intro fib hf
  rw [←expectedValue_add]
  apply expectedValue_mono_of_support
  intro H hH
  have eq := Rat.cast_le (K:=ℝ) |>.mpr (due e r T d fib hf H hH)
  rw [Rat.cast_add] at eq
  exact (ENNReal.ofReal_le_ofReal eq).trans ENNReal.ofReal_add_le
end

section
section
section
variable {sz : Sizes} {D : Type}

open _root_.Uniform2754.Compiler.Tape.Outer
open _root_.Uniform2754.Menu.Transport (Table original)
open _root_.Uniform2754.Menu.Transport.QueueSite (Coord Accepted)
open _root_.Uniform2754.Menu.Transport.QueueSite.Layout
open _root_.Uniform2754.Compiler.Tape (gate)
set_option backward.isDefEq.respectTransparency false

open _root_.Uniform2754.Compiler.Tape (MiddleBlock)
variable {n L : ℕ} {w : Row}
def rechannel (B : MiddleBlock n L w) (i : FibTab) : MiddleBlock n L w :=
  {B with channel := patch B.channel i}
theorem make_public (B : MiddleBlock n L w) (d : _root_.Uniform2754.Compiler.Tape n) :
    PublicPlayer (fun i => (rechannel B i).player d) := by
  rcases B with ⟨sz,K,A,w,a,u,dr,pg,c,game,dist,law,safe,quiet⟩
  exact public_player w a u dr d (patch c) (patched c) pg
theorem empty_public (B : MiddleBlock n L w) (d : _root_.Uniform2754.Compiler.Tape n) :
    PublicPlayer (fun _ => B.player d) := by
  rcases B with ⟨sz,K,A,w,a,u,dr,pg,c,game,dist,law,safe,quiet⟩
  have hc : Public (fun _ => c) := ⟨fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,
    fun _ _ _ _ _ _ _ _ _ _ => rfl⟩
  exact public_player w a u dr d (fun _ => c) hc pg
end

variable {sz : Sizes} {D : Type}

open _root_.Uniform2754.Compiler.Tape.Outer
open _root_.Uniform2754.Menu.Transport (Table original)
open _root_.Uniform2754.Menu.Transport.QueueSite (Coord Accepted)
open _root_.Uniform2754.Menu.Transport.QueueSite.Layout
open _root_.Uniform2754.Compiler.Tape (gate)
set_option backward.isDefEq.respectTransparency false


open _root_.Uniform2754.Compiler.Tape (MiddleBlock)
def statePlayer {q L : ℕ} {w : Row} (B : MiddleBlock q L w) (live : Prop)
    (d : _root_.Uniform2754.Compiler.Tape q) (i : FibTab) :=
  if live then (rechannel B i).player d else B.player d
theorem priced {q L : ℕ} {w : Row} (B : MiddleBlock q L w) (live : Prop)
    (d : _root_.Uniform2754.Compiler.Tape q) :
    PublicPlayer (statePlayer B live d) := by
  unfold statePlayer
  by_cases h : live
  · simp only [if_pos h]
    exact make_public B d
  · simp only [if_neg h]
    exact empty_public B d
end

variable {sz : Sizes} {D : Type}

open _root_.Uniform2754.Compiler.Tape.Outer
open _root_.Uniform2754.Menu.Transport (Table original)
open _root_.Uniform2754.Menu.Transport.QueueSite (Coord Accepted)
open _root_.Uniform2754.Menu.Transport.QueueSite.Layout
open _root_.Uniform2754.Compiler.Tape (gate)
set_option backward.isDefEq.respectTransparency false

open Stopped.Reader
open _root_.Uniform2754.Compiler.Tape (fair meanOf)
variable {E : Type} [Fintype E] (ξ : Law E) (dec : E → BitVec 256 → Option Answer)
    (x : E → Scene) (Q : ℕ) (a : ∀ y, PhysicalData (freshScenes x) Q y)

variable {f : Failures} (h : usable f) (t : E → Carry)
def triedAt (e : E) (T : Table) (d : _root_.Uniform2754.Compiler.Tape (Q-2)) (fib : FibTab) :=
  statePlayer ((x e).pack (Q-2) T (2^40) tightO (.inl rfl)) (T ∈ (x e).z.good) d fib
def retryBill (e : E) (r : Starts) (T : Table) (d : _root_.Uniform2754.Compiler.Tape (Q-2))
    (fib : FibTab) (H : DigTab) :=
  debit (config (x e).game) r (Q-2) h (t e) (triedAt x Q e T d) fib H
theorem charged_rows (law : ∀ e, (x e).dist = decodeLaw (dec e))
    (nn : ∀ y T d, 0 ≤ (a y).fee T d)
    (other : E → Starts → Table → _root_.Uniform2754.Compiler.Tape (Q-2) → FibTab → DigTab → ℚ)
    (b : ℚ) (pos : 0 ≤ b)
    (rest : ∀ e r T d, (expectedValue (SF (dec e)) fun fib => expectedValue (ST (dec e)) fun H =>
      ENNReal.ofReal (other e r T d fib H : ℝ)) ≤ ENNReal.ofReal (b:ℝ))
    (due : ∀ e r T d, ∀ fib ∈ support (SF (dec e)), ∀ H ∈ support (ST (dec e)),
      (a ((e,fib),r,H)).fee T d ≤ retryBill x Q h t e r T d fib H + other e r T d fib H) :
    residualMean (fibLaw ξ dec) (freshScenes x) Q a ≤ ((Q-2:ℕ):ℚ)*(1/2^272) + b := by
  apply residual_bound ξ dec x Q a law nn _ (by positivity)
  intro e r T d
  have paid := player_price (triedAt x Q e T d) (Q-2) (dec e) (config (x e).game) r h (t e) (priced ((x e).pack (Q-2) T (2^40) tightO (.inl rfl)) (T ∈ (x e).z.good) d)
  rw [Rat.cast_add,ENNReal.ofReal_add (Rat.cast_nonneg.mpr (by positivity)) (Rat.cast_nonneg.mpr pos)]
  refine le_trans ?_ (add_le_add paid (rest e r T d))
  rw [←expectedValue_add]
  apply expectedValue_mono_of_support
  intro fib hf
  rw [←expectedValue_add]
  apply expectedValue_mono_of_support
  intro H hH
  have eq := Rat.cast_le (K:=ℝ) |>.mpr (due e r T d fib hf H hH)
  rw [Rat.cast_add] at eq
  exact (ENNReal.ofReal_le_ofReal eq).trans ENNReal.ofReal_add_le
end

variable {sz : Sizes} {D : Type}

open _root_.Uniform2754.Compiler.Tape.Outer
open _root_.Uniform2754.Menu.Transport (Table original)
open _root_.Uniform2754.Menu.Transport.QueueSite (Coord Accepted)
open _root_.Uniform2754.Menu.Transport.QueueSite.Layout
open _root_.Uniform2754.Compiler.Tape (gate)
set_option backward.isDefEq.respectTransparency false

open Stopped.Reader
open _root_.Uniform2754.Compiler.Tape (fair meanOf)
variable {E : Type} [Fintype E] (ξ : Law E) (dec : E → BitVec 256 → Option Answer)
    (x : E → Scene) (Q : ℕ) (a : ∀ y, PhysicalData (freshScenes x) Q y)


open Physical
def wired (p : Basis) (fib : FibTab) : Basis := {p with source := fun d y S => patch (p.source d y S) fib}
variable (p : E → Basis) {f : Failures} (h : usable f)
def encoded (e : E) := decoder (p e).value f
def actualScenes (j : E × FibTab) := (wired (p j.1) j.2).scene f
def originalScenes (e : E) := (p e).scene f
include h in
theorem supply_eq (e : E) :
    (originalScenes (f:=f) p e).dist = decodeLaw (encoded (f:=f) p e) := by
  by_cases hs : strong f
  · simp only [originalScenes,Basis.scene,dif_pos hs,encoded]
  simp only [originalScenes,Basis.scene,dif_neg hs,dif_pos h,encoded]
end Fresh
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754
