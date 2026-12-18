import Uniform2754TransportBottomDriverLiveDigest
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

local notation "IH" => Bounded w a u game C n (sz:=sz)
def issueNext (m : Message) (k : Option (Signature sz) → Raw sz Bool)
    (z : Answer) (p : Option (Salt × _root_.Alias29.Digest.Answer) × State) : RunState sz (K × Coord) :=
  let y := fun i => rel i || (pick U z).grant es m i
  let v := PublicRun.visible (original (w.build a u)) y
  let r := (pick U z).payload es m v p.1
  ((k r,.issue m r :: es),y)
theorem issue_bound (ih : IH) (ok : Timed U es.length)
    (m : Message) (k : Option (Signature sz) → Raw sz Bool) :
    pathAvg w a u (.sign m k) game C (L+1) es rel init past U ≤ reserve X (n+1) (past ∨ seen init) := by
  refine by_digest w a u _ game C _ es rel init past U ih ok no_sign
    (signStep (config game) m init) (issueNext w a u es rel U m k) Prod.snd L
    (fun _ _ => ⟨_,rfl⟩) ?_ ?_
  · intro clear
    have h := signStep_phi_le game.covered C (config game) m init
    rw [unseen game.covered C _ clear] at h
    exact h.trans bot_le
  intro z t
  rw [path_sign]
  have h := ok.agree 0 es (by simp) (put z t) (put z (fun _ => 0)) (by simp [put])
  simp only [h.1,h.2.1,issueNext,pick]
#print axioms issue_bound
def otherNext (q : Query) (k : BitVec 256 → Raw sz Bool)
    (z : Answer) (_ : State) : RunState sz (K × Coord) :=
  let v := PublicRun.visible (original (w.build a u)) rel
  let r := (cached q es).getD ((pick U z).other es q v)
  ((k r,.read q r :: es),rel)
theorem other_bound (quiet : game.oth = pure false) (ih : IH) (ok : Timed U es.length)
    (q : Query) (k : BitVec 256 → Raw sz Bool) (e : frame q = none) :
    pathAvg w a u (.ask q k) game C L es rel init past U ≤ reserve X (n+1) (past ∨ seen init) := by
  refine le_trans (le_of_eq (expose w a u _ game C L es rel init past U (otherStep (config game) init)
    (otherNext w a u es rel U q k) id L ?_)) ?_
  · intro z t
    rw [path_other (e:=e)]
    have h := (ok.agree 0 es (by simp) (put z t) (put z (fun _ => 0))
      (by simp [put])).2.2.2
    simp only [h,otherNext,pick,id]
  · rw [Stopped.silent game quiet]
    refine le_trans ?_ (fresh_move w a u (.ask q k) game C es rel init past)
    apply add_le_add le_rfl
    apply avg_mono
    intro z
    rw [expectedValue_pure]
    exact ih _ _ _ _ _ _ _ (tail_timed es U ok z _)
#print axioms other_bound
end
end Uniform2754.Compiler.Tape
