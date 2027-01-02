import Uniform2754TransportBottomDriverOuterServiceTotal
namespace Uniform2754.Compiler.Tape.Outer.Joint.Meter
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

variable {sz : Sizes} {K A D : Type} {n : ℕ}

variable (J : Gauge K) (pg : Raw sz Bool) (g : Gate sz (K × Coord)) (d : Tape n)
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

local notation "X" => price game C
local notation "seen" => seenMain game.covered C
theorem fresh_move :
    fee (some ((pg,es),rel)) + avg singleDraw (fun z =>
      reserve X n (winNext J pg es rel past z ∨ seen init)) ≤ reserve X (n+1) (past ∨ seen init) := by
  obtain ⟨lo,hi,_⟩ := rates game C
  let st := ((pg,es),rel)
  have hfee : fee (some st) ≤ ENNReal.ofReal (Menu.Transport.Probe.ceiling:ℝ) := by
    apply ENNReal.ofReal_le_ofReal
    apply Rat.cast_le.mpr
    simp only [unitFee]
    split
    · exact Action.middlePair.ni
    exact le_rfl
  have small : Menu.c ≤ X := le_trans (show Menu.c ≤ Alt131.c by decide +kernel) (le_max_left _ _)
  by_cases e : past ∨ seen init
  · rw [(show reserve X (n+1) (past ∨ seen init) = fullCost X (n+1) from if_pos e),← full_add]
    refine add_le_add (hfee.trans (ENNReal.ofReal_le_ofReal (Rat.cast_le.mpr Menu.exact_limits.2.2.1))) ?_
    rw [← avg_const singleDraw (fullCost X n)]
    exact avg_mono _ (fun _ => reserve_le lo hi _ _)
  rw [(show reserve X (n+1) (past ∨ seen init) = Stopped.allowance X (n+1) from if_neg e)]
  let f := fun z => ENNReal.ofReal (flag (mark J z (some st)) : ℝ)
  have cap (z) : reserve X n (winNext J pg es rel past z ∨ seen init) ≤
      Stopped.allowance X n + unused X n * f z := by
    rw [reserve]
    split
    · rename_i hit
      have hm : mark J z (some st) := by unfold winNext at hit; unfold st; tauto
      simp only [full_eq lo hi,f,flag,if_pos hm,Rat.cast_one,ENNReal.ofReal_one,mul_one,le_refl]
    exact le_self_add
  refine (add_le_add hfee (avg_mono singleDraw cap)).trans ?_
  rw [avg_add,avg_const]
  have eq : avg singleDraw (fun z => unused X n * f z) = unused X n * avg singleDraw f := by
    simp only [avg,mul_sum,mul_assoc]
  rw [eq,←add_assoc]
  exact (add_le_add le_rfl (mul_le_mul' le_rfl (incidence J (some st)))).trans (local_add lo hi small n)
#print axioms fresh_move
def Bounded (n : ℕ) :=
  ∀ (pg : Raw sz Bool) (L : ℕ) (es : History sz) (rel : K × Coord → Bool) (init : State)
    (past : Prop) (V : Tape n → Channel sz (K × Coord)), Timed V es.length →
    pathAvg J pg game C L es rel init past V ≤ reserve X n (past ∨ seen init)
local notation "IH" => Bounded J game C n (sz:=sz)
theorem by_digest (ih : IH) (ok : Timed U es.length) (out : Outside (request (pg,es)))
    {Y : Type} (dist : ProbComp Y) (next : Answer → Y → RunState sz (K × Coord))
    (future : Y → State) (l : ℕ)
    (more : ∀ z y, ∃ e, (next z y).1.2 = e :: es)
    (price_ok : ¬seen init → expectedValue dist (fun y => phi game.covered C (future y).core)
      ≤ ENNReal.ofReal (X:ℝ))
    (branch : ∀ z (d : Tape n),
      path (config game) (U (put z d)) J.x frame pg es rel (n+1) L init
        (finalPay J (put z d) game C past) =
      expectedValue dist (fun y => path (config game) (U (put z d)) J.x frame
        (next z y).1.1 (next z y).1.2 (next z y).2 n l (future y)
        (front pg es rel (finalPay J (put z d) game C past)))) :
    pathAvg J pg game C L es rel init past U ≤ reserve X (n+1) (past ∨ seen init) := by
  rw [expose J pg game C L es rel init past U dist next future l branch,
    free_step pg es rel out,zero_add,←avg_const singleDraw (reserve X (n+1) (past ∨ seen init))]
  apply avg_mono
  intro z
  have eq : winNext J pg es rel past z = past :=
    propext (or_iff_left (no_event J pg es rel out z))
  rw [eq]
  refine le_trans ?_ (digest_move game C init past dist future price_ok)
  apply expectedValue_mono
  intro y
  apply ih
  obtain ⟨v,hv⟩ := more z y
  rw [hv]
  exact tail_timed es U ok z v
#print axioms by_digest
def pick (z : Answer) := U (put z (fun _ => 0))

def digestNext (q : Query) (k : BitVec 256 → Raw sz Bool)
    (z : Answer) (p : Option _root_.Alias29.Digest.Answer × State) : RunState sz (K × Coord) :=
  let v := PublicRun.visible J.x rel
  let r := (cached q es).getD ((pick U z).fiber es q v p.1)
  ((k r,.read q r :: es),rel)

theorem hash_bound (ih : IH) (ok : Timed U es.length)
    (q : Query) (k : BitVec 256 → Raw sz Bool) {x m} (e : frame q = some (x,m)) :
    pathAvg J (.ask q k) game C L es rel init past U ≤ reserve X (n+1) (past ∨ seen init) := by
  refine by_digest J _ game C L es rel init past U ih ok (no_frame e)
    (hqStep (config game) x m init) (digestNext J es rel U q k) Prod.snd L
    (fun _ _ => ⟨_,rfl⟩) ?_ ?_
  · intro clear
    have h := hqStep_phi_le game.covered C (config game) x m init
    rw [unseen game.covered C _ clear,zero_add] at h
    exact h.trans (rates game C).2.2
  intro z t
  rw [path_hash (e:=e)]
  have h := (ok.agree 0 es (by simp) (put z t) (put z (fun _ => 0))
    (by simp [put])).2.2.1
  simp only [h,digestNext,pick]
#print axioms hash_bound
end
end Uniform2754.Compiler.Tape.Outer.Joint.Meter
