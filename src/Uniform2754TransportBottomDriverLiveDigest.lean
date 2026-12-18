import Uniform2754TransportBottomDriverLiveMove
import Uniform2754TransportBottomDriverLivePath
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

def Bounded (n : ℕ) :=
  ∀ (pg : Raw sz Bool) (L : ℕ) (es : History sz) (rel : K × Coord → Bool) (init : State)
    (past : Prop) (V : Tape n → Channel sz (K × Coord)), Timed V es.length →
    pathAvg w a u pg game C L es rel init past V ≤ reserve X n (past ∨ seen init)
local notation "IH" => Bounded w a u game C n (sz:=sz)
theorem by_digest (ih : IH) (ok : Timed U es.length) (out : Outside (request (pg,es)))
    {Y : Type} (dist : ProbComp Y) (next : Answer → Y → RunState sz (K × Coord))
    (future : Y → State) (l : ℕ)
    (more : ∀ z y, ∃ e, (next z y).1.2 = e :: es)
    (price_ok : ¬seen init → expectedValue dist (fun y => phi game.covered C (future y).core)
      ≤ ENNReal.ofReal (X:ℝ))
    (branch : ∀ z (d : Tape n),
      path (config game) (U (put z d)) (original (w.build a u)) frame pg es rel (n+1) L init
        (finalPay w a u (put z d) game C past) =
      expectedValue dist (fun y => path (config game) (U (put z d)) (original (w.build a u)) frame
        (next z y).1.1 (next z y).1.2 (next z y).2 n l (future y)
        (front pg es rel (finalPay w a u (put z d) game C past)))) :
    pathAvg w a u pg game C L es rel init past U ≤ reserve X (n+1) (past ∨ seen init) := by
  rw [expose w a u pg game C L es rel init past U dist next future l branch,
    no_fee w a u pg es rel out,zero_add,←avg_const singleDraw (reserve X (n+1) (past ∨ seen init))]
  apply avg_mono
  intro z
  have eq : winNext w a u pg es rel past z = past :=
    propext (or_iff_left (no_mark w a u pg es rel out z))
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
  let v := PublicRun.visible (original (w.build a u)) rel
  let r := (cached q es).getD ((pick U z).fiber es q v p.1)
  ((k r,.read q r :: es),rel)

theorem hash_bound (ih : IH) (ok : Timed U es.length)
    (q : Query) (k : BitVec 256 → Raw sz Bool) {x m} (e : frame q = some (x,m)) :
    pathAvg w a u (.ask q k) game C L es rel init past U ≤ reserve X (n+1) (past ∨ seen init) := by
  refine by_digest w a u _ game C L es rel init past U ih ok (no_frame e)
    (hqStep (config game) x m init) (digestNext w a u es rel U q k) Prod.snd L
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
end Uniform2754.Compiler.Tape
