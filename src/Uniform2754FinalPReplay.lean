import Uniform2754FinalReplay
import Uniform2754FinalPStrong
import Uniform2754FinalPSmall
import Uniform2754DrawPBatch
import Uniform2754DrawPDraw
namespace Short2755.Primary.RootGame.Alias29.External.Strong2754P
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
open _root_.Alias29.U2754.Digest (Answer Ticket Place)
open CellChoice.Build
open KeyTail
open Distinct
variable (P : _root_.Alias29.U2754.DigestP.Point)
variable {K Msg B : Type} [Fintype K] [Fintype Msg] [DecidableEq Msg] [Fintype B]
    (ν : Law K) (u : K → Spec P) (adv : K → Adv Salt Msg Answer) (q : ℕ) (w : Row)
local notation "G" => (fun k => Spec.game (u k))
local notation "M" => (fun k => Spec.m (u k))
local notation "T" => (fun k => Wide.Scan2754P.Input.t (Spec.toInput (u k)))
local notation "I" => Space G adv q (2^40) w
local notation "R" => trial ν G adv q (2^40) w

theorem trial_ev (f : I → ℚ) : (R).tape.ev f =
    ν.ev (fun k => (sample (G k) (adv k) q (2^40) w).law.ev (fun z => f ⟨k,z⟩)) :=
  jointLaw.ev ν (fun k => (sample (G k) (adv k) q (2^40) w).law) f

def view (f : K → (c : Place → ℕ) → Body c → Place → ℚ) (j : Place) (i : I) :=
  Draw2754P.observed P (u i.1).m (u i.1).t (fun c H => f i.1 c H j)
    (u i.1).oth (adv i.1) q (2^40) w.cap i.2

variable {d : Load.Grid B} (a : Load.TableLaw d)
def ordinary := view P u adv q w (fun k c H j => a.readAt M k c j (H j))

theorem ordinary_replay :
    Draw2754P.replay P a w ν M (R).tape.toLaw (ordinary P u adv q w a) T := by
  intro f
  rw [trial_ev]
  apply congrArg ν.ev
  funext k
  rw [←Draw2754P.all_collected P (u k).m (u k).t _ (u k).oth (adv k) q (2^40) w.cap]
  apply congrArg (tapeSample (2^26) (Draw2754P.pass P (u k).m (u k).t)
    (Draw2754P.dist P (u k).m (u k).t) (u k).oth (adv k) q (2^40) w.cap).law.ev
  funext i
  exact (Draw2754P.collect_apply P f (fun c H j => a.readAt M k c j (H j)) _ _ _).symm

variable {c : Load.Charges} (b : Load.HighLaw c)
def high := view P u adv q w (fun k r H j => b.readAt M k j r H)

theorem high_replay (j : Place) :
    (R).tape.ev (high P u adv q w b j) ≤ ν.ev fun k =>
      batch (Draw2754P.conditionalDraw P (M k) (T k)) (b.readAt M k j)
        (2^40+w.cap) (fun _ => 0) default := by
  rw [trial_ev]
  apply RootGame.mono
  intro k
  exact (Draw2754P.all_collected P (u k).m (u k).t (b.readAt M k j) (u k).oth (adv k)
    q (2^40) w.cap).le
/-- The same bound in the raw form: the live conditional draw is the raw one for any raw carry. -/
theorem high_replay_raw (old : K → _root_.Alias29.Digest.Carry) (j : Place) :
    (R).tape.ev (high P u adv q w b j) ≤ ν.ev fun k =>
      batch (Load.conditionalDraw (M k) (old k)) (b.readAt M k j)
        (2^40+w.cap) (fun _ => 0) default := by
  have h := high_replay P ν u adv q w b j
  have e : ∀ k, Draw2754P.conditionalDraw P (M k) (T k) = Load.conditionalDraw (M k) (old k) :=
    fun k => Draw2754P.same_draw P (M k) (T k) (old k)
  simp only [e] at h
  exact h
#print axioms ordinary_replay
#print axioms high_replay
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P
