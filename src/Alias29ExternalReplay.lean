import Alias29ExternalBatch
namespace Short2755.Primary.RootGame.Alias29.External
open Windows RateAudit Finset Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 350000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000
open Census _root_.Alias29.Digest Batch
structure Model where
  m : Mask (Fin 512)
  t : Carry
  oth : ProbComp Bool
  covered : List Answer → Answer → Prop
  mono : ∀ (a b : List Answer) (g : Answer), (∀ y ∈ a, y ∈ b) → covered a g → covered b g
  other : expectedValue oth (fun b => ShrincsGolfCandidate.Bgs4.Ext2899.R97.ind (b = true)) ≤
    ENNReal.ofReal (Alt131.c:ℝ)
def Model.game (u : Model) : Game Answer := ⟨pass u.m u.t,dist u.m u.t,u.oth,u.covered,u.mono,u.other⟩
variable {K Msg B : Type} [Fintype K] [Fintype Msg] [DecidableEq Msg] [Fintype B]
    (ν : Law K) (u : K → Model) (adv : K → Adv Salt Msg Answer) (q : ℕ) (w : Row)
local notation "G" => (fun k => Model.game (u k))
local notation "M" => (fun k => Model.m (u k))
local notation "T" => (fun k => Model.t (u k))
local notation "I" => Space G adv q (2^40) w
local notation "R" => trial ν G adv q (2^40) w

theorem trial_ev (f : I → ℚ) : (R).tape.ev f =
    ν.ev (fun k => (sample (G k) (adv k) q (2^40) w).law.ev (fun z => f ⟨k,z⟩)) :=
  jointLaw.ev ν (fun k => (sample (G k) (adv k) q (2^40) w).law) f

def view (f : K → (c : Place → ℕ) → Body c → Place → ℚ) (j : Place) (i : I) :=
  observed (u i.1).m (u i.1).t (fun c H => f i.1 c H j)
    (u i.1).oth (adv i.1) q (2^40) w.cap i.2

variable {d : Load.Grid B} (a : Load.TableLaw d)
def ordinary := view u adv q w (fun k c H j => a.readAt M k c j (H j))

theorem ordinary_replay :
    a.Replay w ν M (R).tape.toLaw (ordinary u adv q w a) T := by
  intro f
  rw [trial_ev]
  apply congrArg ν.ev
  funext k
  rw [←all_collected (u k).m (u k).t _ (u k).oth (adv k) q (2^40) w.cap]
  apply congrArg (tapeSample (2^26) (pass (u k).m (u k).t) (dist (u k).m (u k).t)
    (u k).oth (adv k) q (2^40) w.cap).law.ev
  funext i
  exact (collect_apply f (fun c H j => a.readAt M k c j (H j)) _ _ _).symm

variable {c : Load.Charges} (b : Load.HighLaw c)
def high := view u adv q w (fun k r H j => b.readAt M k j r H)

theorem high_replay :
    b.Replay w ν M T (R).tape.toLaw (high u adv q w b) := by
  intro j
  rw [trial_ev]
  apply RootGame.mono
  intro k
  exact (all_collected (u k).m (u k).t (b.readAt M k j) (u k).oth (adv k)
    q (2^40) w.cap).le
#print axioms ordinary_replay
#print axioms high_replay
end
end Short2755.Primary.RootGame.Alias29.External
