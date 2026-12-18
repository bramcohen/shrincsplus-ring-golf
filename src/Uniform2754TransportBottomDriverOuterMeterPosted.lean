import Uniform2754TransportBottomDriverOuterMeterBound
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

def revised (f : CoreState) (n : ℕ) :=
  states J.x (c.responding frame (fun z => digestAt f z.1 z.2) (signedAt f)) pg n
def reward : Reader.Reward Message _root_.Alias29.Digest.Answer where
  hit f := ∃ i, mark J (d i) (revised J pg c f n i)
  fee f := ∑ i : Fin n, fee (revised J pg c f n i)
def player (t : Tape n) := ((V t).project J.x pg [] (fun _ => false)).player
theorem active_eq (b e : List _root_.Alias29.Digest.Answer) (safe : pg.Safe L)
    (y : State) :
    let l := c.prefixOf J.x frame (fun z => digestAt y.core z.1 z.2) (signedAt y.core)
      n pg [] (fun _ => false) L
    finalPay J d game (b++e) False y l = Stopped.Reader.active game (reward J pg d c) b e y := by
  intro l
  let reads := revised J pg c y.core n
  have eq (i : Fin n) : l[i.val]? = reads i := by
    unfold l
    rw [public_prefix]
    exact (states_eq _ _ _ _ _ safe i).symm
  unfold finalPay Stopped.Reader.active
  simp only [eq,false_or]
  rw [add_comm]
  apply congrArg₂ (· + ·)
  · have h : ((∃ i, mark J (d i) (reads i)) ∨ seenMain game.covered (b++e) y) ↔
        (seenMain game.covered (b++e) y ∨ (reward J pg d c).hit { y.core with otherBad := false }) := or_comm
    exact if_congr h rfl rfl
  rfl
local notation "AA" => player J pg V
local notation "RR" => fun t : Tape n => reward J pg t (V t)
theorem fixed_pay (row : Row) (safe : pg.Safe L) (quiet : game.oth = pure false)
    (timed : Timed V 0) : FixedLists (fair n) game AA n L row RR := by
  intro b e _ _
  let y : State := initSt b e
  have bound := bounded J game (b++e) quiet n pg L [] (fun _ => false) y False V timed
  have he : ¬ seenMain game.covered (b++e) y := by simp [y,initSt,seenMain,emptyCore]
  rw [reserve,if_neg (by simp [he])] at bound
  refine le_trans ?_ bound
  unfold pathAvg
  apply avg_mono
  intro t
  unfold path EV
  apply expectedValue_mono
  intro z
  exact (active_eq J pg t (V t) game L b e safe z).symm.le
theorem posted_pay (row : Row) (safe : pg.Safe L) (quiet : game.oth = pure false)
    (timed : Timed V 0)
    (dd : ProbComp (Option _root_.Alias29.Digest.Answer)) (eq : 𝒮[accDist (config game)] = 𝒮[dd]) :
    avg (fair n) (fun t => tables game dd (AA t) n L ((RR) t)) ≤
      avg (fair n) (Stopped.Reader.posted game AA n L row) :=
  averaged _ _ _ _ _ _ _ _ eq (fixed_pay J pg game L V row safe quiet timed)
#print axioms posted_pay

end
end Uniform2754.Compiler.Tape.Outer.Joint.Meter
