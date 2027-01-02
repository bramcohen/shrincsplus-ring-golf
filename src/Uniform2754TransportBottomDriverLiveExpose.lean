import Uniform2754TransportBottomDriverLiveReserve
import Uniform2754TransportBottomDriverLivePath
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

structure Timed (j : ℕ) : Prop where
  agree : ∀ (i : Fin n) (h : History sz), h.length = j + i.val → ∀ d e : Tape n, d i = e i →
    (V d).grant h = (V e).grant h ∧ (V d).payload h = (V e).payload h ∧
    (V d).fiber h = (V e).fiber h ∧ (V d).other h = (V e).other h

theorem wrapped_timed : Timed (n:=n) (fun t => wrapped w a u draw (gate w) t c) 0 := by
  constructor
  intro i h eq d e same
  have he : h.length = i.val := by omega
  have hn : h.length < n := by omega
  have ne : (⟨h.length,hn⟩ : Fin n) = i := Fin.ext he
  have hr : routed w a u draw (gate w) d h = routed w a u draw (gate w) e h := by
    funext q v z
    simp only [routed,dif_pos hn,ne,same]
  exact ⟨rfl,rfl,by simp only [wrapped,hr],by simp only [wrapped,hr]⟩

variable (U : Tape (n+1) → Channel sz (K × Coord))
def tailChannel (z : Answer) (d : Tape n) := U (put z d)
theorem tail_timed (ok : Timed U es.length) (z : Answer) (v : Event sz) :
    Timed (tailChannel U z) (v::es).length := by
  constructor
  intro i h e d f hv
  apply ok.agree i.succ h
  · simp at e; simp; omega
  simp only [put,Fin.cons_succ,hv]

def pathAvg :=
  avg (fair n) (fun t => path (config game) (V t) (original (w.build a u)) frame pg es rel n L init
    (finalPay w a u t game C past))

open Uniform2754.Menu.Transport (packet Read Field)
open Short2755.Primary.RootGame.Alias29.External.Projection (msg words frame_eq)
open ShrincsGolfCandidate.S2795.Wire
def Outside (j : ℕ) := ∀ b v (y : Read Menu.Half), j ≠ packet b v y
theorem no_fee (h : Outside (request (pg,es))) :
    atFee w a u (some ((pg,es),rel)) = 0 := by
  have hn : ¬(w.firstOperand (w.build a u).excluded rel (request (pg,es))).isSome := by
    unfold firstOperand RequestView.parse
    split
    · rename_i e
      obtain ⟨_,b,v,y,eq,_⟩ := e
      exact (h b v y eq).elim
    simp [classify]
  simp only [atFee,feeAt,if_neg hn,Rat.cast_zero,ENNReal.ofReal_zero]
theorem no_mark (h : Outside (request (pg,es))) (v : Answer) :
    ¬ atMark w a u v (some ((pg,es),rel)) := by
  rintro ⟨q,eq,_⟩
  cases pg with
  | done | sign => contradiction
  | ask j k =>
    simp only [Option.bind_some,observation] at eq
    split at eq
    · rename_i e
      obtain ⟨o,_,b,f,y,hh,_⟩ := of_decide_eq_true e.2
      exact h b f y hh
    contradiction

theorem no_sign : Outside (2^512) := by
  intro b v y h
  have lt : packet b v y < 2^512 := by
    cases y <;> first | exact Calls.Wire.Ring.bound _ | exact Calls.Wire.Root.bound _
  omega
theorem tag_outside {j : ℕ} (h : j % 2^64 = 3) : Outside j := by
  intro b v y eq
  rw [eq] at h
  cases y <;> simp only [packet,Calls.Wire.Ring.packet,Calls.Wire.Root.packet] at h <;> omega

theorem frame_tag (q : Query) (h : q.1 = 0) (k : unpackWord q.2 0 = 3) : Outside (addr q) := by
  have key := congrArg BitVec.toNat k
  simp only [unpackWord,BitVec.extractLsb'_toNat,Nat.mul_zero,Nat.shiftRight_zero] at key
  rw [addr,if_pos h]
  exact tag_outside key

theorem no_frame {q : Query} {z} (e : frame q = some z) : Outside (addr q) := by
  rcases z with ⟨r,m⟩
  rw [← frame_eq.mp e]
  exact frame_tag _ rfl (query_word 1 (by decide) (words r m) (j:=0) (by decide))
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
def winNext (z : Answer) := past ∨ atMark w a u z (some ((pg,es),rel))

theorem expose {Y : Type} (dist : ProbComp Y) (next : Answer → Y → RunState sz (K × Coord))
    (future : Y → State) (l : ℕ)
    (branch : ∀ z (d : Tape n),
      path (config game) (U (put z d)) (original (w.build a u)) frame pg es rel (n+1) L init
        (finalPay w a u (put z d) game C past) =
      expectedValue dist (fun y => path (config game) (U (put z d)) (original (w.build a u)) frame
        (next z y).1.1 (next z y).1.2 (next z y).2 n l (future y)
        (front pg es rel (finalPay w a u (put z d) game C past)))) :
    pathAvg w a u pg game C L es rel init past U =
    atFee w a u (some ((pg,es),rel)) + avg singleDraw (fun z => expectedValue dist fun y =>
      pathAvg w a u (next z y).1.1 game C l (next z y).1.2 (next z y).2 (future y)
        (winNext w a u pg es rel past z) (tailChannel U z)) := by
  unfold pathAvg
  rw [avg_put,←avg_const singleDraw (atFee w a u (some ((pg,es),rel))),←avg_add]
  apply congrArg (avg singleDraw)
  funext z
  have eq (d : Tape n) : front pg es rel (finalPay w a u (put z d) game C past) =
      fun y l => atFee w a u (some ((pg,es),rel)) +
        finalPay w a u d game C (winNext w a u pg es rel past z) y l := by
    funext y l'
    exact final_front w a u d game C es rel past z pg y l'
  simp only [branch z,eq]
  simp only [path,EV,expectedValue_add,ev_const,avg_add,avg_const]
  congr 1
  exact avg_ev (fair n) dist (fun t y => path (config game) (U (put z t)) (original (w.build a u)) frame
    (next z y).1.1 (next z y).1.2 (next z y).2 n l (future y)
    (finalPay w a u t game C (winNext w a u pg es rel past z)))
end
end Uniform2754.Compiler.Tape
