import Uniform2754TransportBottomDriverLiveActive
import Uniform2754TransportBottomDriverLiveStep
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

open Short2755.Primary.RootGame.Alias29.External
open Short2755.Primary.RootGame.Alias29.External.Stopped
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
variable (other : Tape n → CoreState → Prop) (fee : Tape n → CoreState → ℚ)
    (game : Game _root_.Alias29.Digest.Answer) (row : Row) (L : ℕ)
def joinedReward (t : Tape n) : Reward Message _root_.Alias29.Digest.Answer where
  hit y := other t y ∨ (middleReward w a u draw pg g t c).hit y
  fee y := (middleReward w a u draw pg g t c).fee y + ENNReal.ofReal (fee t y:ℝ)
def activeSide (b e : List _root_.Alias29.Digest.Answer) (t : Tape n) (s : State) :=
  seenMain game.covered (b++e) s ∨ other t {s.core with otherBad := false}
def activeFee (t : Tape n) (s : State) := fee t {s.core with otherBad := false}
def players (t : Tape n) :=
  ((wrapped w a u draw g t c).project (original (w.build a u)) pg [] (fun _ => false)).player
local notation "AA" => players w a u draw pg g c (n:=n)
local notation "RR" => joinedReward w a u draw pg g c other fee
def ByLists : Prop := ∀ b e : List _root_.Alias29.Digest.Answer, b.length = L → e.length = row.cap →
  Nonempty (LiveData w a u draw pg g c (config game) L (initSt b e) (price game (b++e))
    (activeSide other game b e) (activeFee fee))

theorem fixed_lists (safe : pg.Safe L)
    (proof : ByLists w a u draw pg g c other fee game row L) :
    FixedLists (fair n) game AA n L row RR := by
  intro b e hb he
  obtain ⟨p⟩ := proof b e hb he
  have low : Menu.c ≤ price game (b++e) :=
    le_trans (show Menu.c ≤ Alt131.c by decide +kernel) (le_max_left _ _)
  obtain ⟨lo,hi,_⟩ := rates game (b++e)
  have z := shown_cost w a u draw pg g c (config game) L (initSt b e) (price game (b++e))
    (activeSide other game b e) (activeFee fee) p low safe lo hi
  refine le_trans ?_ z
  apply avg_mono
  intro t
  apply expectedValue_mono
  intro y
  simp only [Stopped.Reader.active,shown,joinedReward,activeFee,activeSide]
  refine add_le_add ?_ le_rfl
  have aux {p q : Prop} {a : Decidable p} {b : Decidable q} (h : p ↔ q) :
      @ite ℝ≥0∞ p a 1 0 ≤ @ite ℝ≥0∞ q b 1 0 := by
    cases a <;> cases b <;> simp_all only [iff_true,iff_false,not_true_eq_false,iff_self,not_false_eq_true] <;> first | exact le_rfl | tauto
  exact aux or_assoc.symm

theorem live_averaged (safe : pg.Safe L)
    (proof : ByLists w a u draw pg g c other fee game row L)
    (dd : ProbComp (Option _root_.Alias29.Digest.Answer))
    (eq : 𝒮[accDist (config game)] = 𝒮[dd]) :
    avg (fair n) (fun t => tables game dd (AA t) n L (RR t)) ≤
      avg (fair n) (posted game AA n L row) :=
  averaged _ _ _ _ _ _ _ _ eq (fixed_lists w a u draw pg g c other fee game row L safe proof)
#print axioms live_averaged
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


open Short2755.Primary.RootGame.Alias29.External
open Short2755.Primary.RootGame.Alias29.External.Stopped
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open Channel.Live

variable (game : Game _root_.Alias29.Digest.Answer) (C : List _root_.Alias29.Digest.Answer)
    (L : ℕ) (es : History sz) (rel : K × Coord → Bool) (init : State) (past : Prop)

variable (V : Tape n → Channel sz (K × Coord))

local notation "AA" => players w a u draw pg (gate w) c (n:=n)
local notation "RR" => fun t : Tape n => middleReward w a u draw pg (gate w) t c
theorem middle_fixed (row : Row) (safe : pg.Safe L) (quiet : game.oth = pure false) :
    FixedLists (fair n) game AA n L row RR := by
  intro b e _ _
  let y : State := initSt b e
  let V := fun t : Tape n => wrapped w a u draw (gate w) t c
  have bound := bounded w a u game (b++e) quiet n pg L [] (fun _ => false) y False V
    (wrapped_timed w a u draw c)
  have he : ¬ seenMain game.covered (b++e) y := by simp [y,initSt,seenMain,emptyCore]
  rw [reserve,if_neg (by simp [he])] at bound
  refine le_trans ?_ bound
  unfold pathAvg
  apply avg_mono
  intro t
  unfold path EV
  apply expectedValue_mono
  intro z
  exact (active_eq w a u draw pg t c game L b e safe z).symm.le

theorem middle_averaged (row : Row) (safe : pg.Safe L) (quiet : game.oth = pure false)
    (dd : ProbComp (Option _root_.Alias29.Digest.Answer)) (eq : 𝒮[accDist (config game)] = 𝒮[dd]) :
    avg (fair n) (fun t => tables game dd (AA t) n L ((RR) t)) ≤
      avg (fair n) (Stopped.Reader.posted game AA n L row) :=
  averaged _ _ _ _ _ _ _ _ eq (middle_fixed w a u draw pg c game L row safe quiet)
#print axioms middle_averaged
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

open Short2755.Primary.RootGame.Alias29.External
open Short2755.Primary.RootGame.Alias29.External.Stopped
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
structure MiddleBlock (q L : ℕ) (row : Row) where
  sz : Sizes
  Index : Type
  SetupType : Type
  layout : Layout Index
  menu : Index → Accepted
  initial : Setup Index SetupType
  extra : Layout.Output Index → Label → Menu.Extra
  task : Raw sz Bool
  channel : Channel sz (Index × Coord)
  game : Game _root_.Alias29.Digest.Answer
  dist : ProbComp (Option _root_.Alias29.Digest.Answer)
  law : 𝒮[accDist (config game)] = 𝒮[dist]
  safe : task.Safe L
  quiet : game.oth = pure false
namespace MiddleBlock
variable {q L : ℕ} {row : Row} (z : MiddleBlock q L row)
def player := players z.layout z.menu z.initial z.extra z.task (gate z.layout) z.channel (n:=q)
def reward (t : Tape q) := middleReward (n:=q) z.layout z.menu z.initial z.extra z.task (gate z.layout) t z.channel
def tableBill := avg (fair q) (fun t => tables z.game z.dist (z.player t) q L (z.reward t))
def terminal (d : Tape q) (r : Starts) (H : DigTab) :=
  (erun (config z.game) r H (z.player d) q L emptyCore).1
def payment (d : Tape q) (r : Starts) (H : DigTab) :=
  readout z.game (z.reward d) (z.terminal d r H)
theorem charged_le :
    z.tableBill ≤ avg (fair q) (Stopped.Reader.posted z.game z.player q L row) :=
  middle_averaged z.layout z.menu z.initial z.extra z.task z.channel z.game L row z.safe z.quiet z.dist z.law
#print axioms charged_le
end MiddleBlock
end
end Uniform2754.Compiler.Tape
