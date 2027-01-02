import Uniform2754TransportBottomDriverLiveSwap
import Uniform2754TransportBottomDriverMiddleReadout
namespace Uniform2754.Compiler.Tape
open ShrincsGolf
open Uniform2754.Menu (Answer Label)
open Uniform2754.Menu.Transport (original)
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open scoped Classical
noncomputable section
set_option exponentiation.threshold 550
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000
section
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

namespace Mixed
variable {I Y : Type} [Fintype I] (μ : Law I) (p : I → ProbComp Y)
    (samp : ∀ i, Sample (p i))
abbrev Atom := Σ i : I, (samp i).I
def law : Law (Atom p samp) :=
  ⟨fun z => μ.wt z.1 * (samp z.1).law.wt z.2,
   fun z => mul_nonneg (μ.pos _) ((samp z.1).law.pos _),by
     rw [Fintype.sum_sigma]
     simp only [←mul_sum]
     conv_lhs => arg 2; ext i; rw [(samp i).law.unit,mul_one]
     exact μ.unit⟩
def event (z : Atom p samp) := (z.1,(samp z.1).out z.2)
theorem exact_law (f : I × Y → ℝ≥0∞) :
    avg μ (fun i => expectedValue (p i) (fun y => f (i,y))) =
      avg (law μ p samp) (fun z => f (event p samp z)) := by
  unfold avg
  rw [Fintype.sum_sigma]
  apply sum_congr rfl
  intro i _
  dsimp only
  rw [← (samp i).exact_ev,sum_mul]
  apply sum_congr rfl
  intro j _
  simp only [law,event,Rat.cast_mul,ENNReal.ofReal_mul (Rat.cast_nonneg.mpr (μ.pos i))]
  simp only [mul_assoc,mul_left_comm,mul_comm]
#print axioms exact_law
end Mixed
namespace Mixed
def uniformLaw (n : ℕ) : Law (Fin (n+1)) := ⟨fun _ => ((n:ℚ)+1)⁻¹,fun _ => by positivity,by
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  exact mul_inv_cancel₀ (by positivity)⟩
theorem uniform_eq (n : ℕ) (f : Fin (n+1) → ℝ≥0∞) :
    expectedValue (OracleSpec.query (spec:=unifSpec) n : ProbComp (Fin (n+1))) f =
    avg (uniformLaw n) f := by
  rw [expectedValue_def,tsum_fintype,avg]
  apply sum_congr rfl
  intro j _
  rw [probOutput_query,mul_comm]
  change f j * ((Fintype.card (Fin (n+1)) : ℝ≥0∞)⁻¹) =
    f j * ENNReal.ofReal ((((n:ℚ)+1)⁻¹ : ℚ) : ℝ)
  simp [ENNReal.ofReal_inv_of_pos (by positivity : (0:ℝ) < n + 1),ENNReal.ofReal_add]

theorem exists_sample {Y : Type} (p : ProbComp Y) : Nonempty (Sample p) := by
  induction p using OracleComp.inductionOn with
  | pure y =>
    exact ⟨⟨Unit,⟨fun _ => 1,fun _ => by decide,by simp⟩,fun _ => by exact zero_lt_one,
      fun _ => y, fun f => by simp⟩⟩
  | query_bind n k ih =>
    let a := fun i => Classical.choice (ih i)
    refine ⟨⟨Atom k a,law (uniformLaw n) k a,?_,fun z => (a z.1).out z.2,?_⟩⟩
    · intro i
      exact mul_pos (by change (0:ℚ) < ((n:ℚ)+1)⁻¹; positivity) ((a i.1).pos i.2)
    · intro f
      rw [expectedValue_bind,uniform_eq]
      have h := exact_law (uniformLaw n) k a (fun y => f y.2)
      dsimp only at h
      rw [h]
      unfold avg
      apply sum_congr rfl
      intro i _
      exact mul_comm _ _
def fixedSample {Y : Type} (p : ProbComp Y) := Classical.choice (exists_sample p)
#print axioms fixedSample
end Mixed
end

section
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
