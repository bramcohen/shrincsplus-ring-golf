import Uniform2754TransportBottomDriverOuterServiceTotal
namespace Uniform2754.Compiler.Tape.Outer.Joint.Meter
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

structure Gauge (K : Type) where
  x : K × Coord → Label
  predict : Query → Option Label
  off : ∀ q, Outside (addr q) → predict q = none
variable (J : Gauge K)
variable (pg : Raw sz Bool) (g : Gate sz (K × Coord)) (d : Tape n)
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

variable (U : Tape (n+1) → Channel sz (K × Coord))
def unitFee (s : Snapshot sz K) : ℚ :=
  match s with
  | none => 0
  | some p => if Outside (request p.1) then 0 else Menu.Transport.Probe.ceiling
def fee (s : Snapshot sz K) := ENNReal.ofReal (unitFee s:ℝ)
def nextLabel (s : Snapshot sz K) := s.bind (fun p => (Run.askAt p.1).bind J.predict)
def mark (z : Answer) (s : Snapshot sz K) := nextLabel J s = some (Menu.label z)
theorem free_step (h : Outside (request (pg,es))) :
    fee (some ((pg,es),rel)) = 0 := by simp [fee,unitFee,h]
theorem no_event (h : Outside (request (pg,es))) (v : Answer) :
    ¬ mark J v (some ((pg,es),rel)) := by
  cases pg with
  | done | sign => simp [mark,nextLabel,Run.askAt]
  | ask q k =>
    change Outside (addr q) at h
    simp only [mark,nextLabel,Run.askAt,Option.bind_some]
    split <;> simp [J.off q h]
theorem incidence (s : Snapshot sz K) :
    avg singleDraw (fun z => ENNReal.ofReal (flag (mark J z s):ℝ)) ≤ ENNReal.ofReal (Menu.m:ℝ) := by
  rw [avg_nonneg _ _ (by intro i; unfold flag; split <;> decide)]
  apply ENNReal.ofReal_le_ofReal
  apply Rat.cast_le.mpr
  have h := Services.targetRate (nextLabel J s)
  rw [div_eq_mul_inv,mul_comm,mul_sum] at h
  exact h
def finalPay (y : State) (l : States sz K) :=
  (∑ i : Fin n, fee l[i.val]?) +
  (if (past ∨ ∃ i, mark J (d i) l[i.val]?) ∨ seenMain game.covered C y then 1 else 0)

theorem final_front (z : Answer) (t : Raw sz Bool) (y : State) (l : States sz K) :
    front t es rel (finalPay J (put z d) game C past) y l =
      fee (some ((t,es),rel)) + finalPay J d game C
        (past ∨ mark J z (some ((t,es),rel))) y l := by
  unfold front finalPay
  rw [Fin.sum_univ_succ]
  simp only [put,Fin.val_zero,Fin.val_succ,List.getElem?_cons_zero,List.getElem?_cons_succ,
    Fin.cons_zero,Fin.cons_succ,add_assoc]
  congr 1
  congr 1
  have aux {p q : Prop} {a : Decidable p} {b : Decidable q} (h : p ↔ q) :
      @ite ℝ≥0∞ p a 1 0 = @ite ℝ≥0∞ q b 1 0 := by
    have he := propext h
    subst q
    rw [Subsingleton.elim a b]
  apply aux
  simp only [Fin.exists_fin_succ,put,Fin.cons_zero,Fin.cons_succ,Fin.val_zero,Fin.val_succ,
    List.getElem?_cons_zero,List.getElem?_cons_succ,or_assoc]
#print axioms final_front
def pathAvg :=
  avg (fair n) (fun t => path (config game) (V t) J.x frame pg es rel n L init
    (finalPay J t game C past))
def winNext (z : Answer) := past ∨ mark J z (some ((pg,es),rel))

theorem expose {Y : Type} (dist : ProbComp Y) (next : Answer → Y → RunState sz (K × Coord))
    (future : Y → State) (l : ℕ)
    (branch : ∀ z (d : Tape n),
      path (config game) (U (put z d)) J.x frame pg es rel (n+1) L init
        (finalPay J (put z d) game C past) =
      expectedValue dist (fun y => path (config game) (U (put z d)) J.x frame
        (next z y).1.1 (next z y).1.2 (next z y).2 n l (future y)
        (front pg es rel (finalPay J (put z d) game C past)))) :
    pathAvg J pg game C L es rel init past U =
    fee (some ((pg,es),rel)) + avg singleDraw (fun z => expectedValue dist fun y =>
      pathAvg J (next z y).1.1 game C l (next z y).1.2 (next z y).2 (future y)
        (winNext J pg es rel past z) (tailChannel U z)) := by
  unfold pathAvg
  rw [avg_put,←avg_const singleDraw (fee (some ((pg,es),rel))),←avg_add]
  apply congrArg (avg singleDraw)
  funext z
  have eq (d : Tape n) : front pg es rel (finalPay J (put z d) game C past) =
      fun y l => fee (some ((pg,es),rel)) +
        finalPay J d game C (winNext J pg es rel past z) y l := by
    funext y l'
    exact final_front J d game C es rel past z pg y l'
  simp only [branch z,eq]
  simp only [path,EV,expectedValue_add,ev_const,avg_add,avg_const]
  congr 1
  exact avg_ev (fair n) dist (fun t y => path (config game) (U (put z t)) J.x frame
    (next z y).1.1 (next z y).1.2 (next z y).2 n l (future y)
    (finalPay J t game C (winNext J pg es rel past z)))
#print axioms expose
end
end Uniform2754.Compiler.Tape.Outer.Joint.Meter
