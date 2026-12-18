import Uniform2754TransportBottomDriverLiveBounded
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

local notation "chan" => wrapped w a u draw (gate w) d c
local notation "rew" => middleReward w a u draw pg (gate w) d c
local notation "Y" => original (w.build a u)

theorem nnfee (z : Snapshot sz K) : 0 ≤ feeAt w a u z := by
  cases z with
  | none => exact le_rfl
  | some p =>
    simp only [feeAt]
    split
    · exact div_nonneg Menu.exact_limits.1 (sub_pos.mpr Menu.exact_limits.2.1).le
    exact le_rfl

theorem mark_view (i : Fin n) (z : Snapshot sz K) :
    atMark w a u (d i) z ↔ outputAt w a u (gate w) d i z := by
  cases z with
  | none => simp [atMark,outputAt]
  | some => rfl

theorem active_eq (b e : List _root_.Alias29.Digest.Answer) (safe : pg.Safe L)
    (y : State) :
    let l := (chan).prefixOf Y frame (fun z => digestAt y.core z.1 z.2) (signedAt y.core)
      n pg [] (fun _ => false) L
    finalPay w a u d game (b++e) False y l = Stopped.Reader.active game rew b e y := by
  intro l
  let reads := rebuilt w a u pg chan y.core n
  have eq (i : Fin n) : l[i.val]? = reads i := by
    unfold l
    rw [public_prefix]
    exact (states_eq _ _ _ _ _ safe i).symm
  unfold finalPay Stopped.Reader.active
  simp only [eq,false_or]
  rw [add_comm]
  apply congrArg₂ (· + ·)
  · have h : ((∃ i, atMark w a u (d i) (reads i)) ∨ seenMain game.covered (b++e) y) ↔
        (seenMain game.covered (b++e) y ∨ (rew).hit { y.core with otherBad := false }) := by
      rw [or_comm]
      exact or_congr Iff.rfl (exists_congr (fun i => mark_view w a u d i (reads i)))
    exact if_congr h rfl rfl
  · change (∑ i, ENNReal.ofReal (feeAt w a u (reads i):ℝ)) =
      ENNReal.ofReal ((∑ i, feeAt w a u (reads i):ℚ):ℝ)
    rw [Rat.cast_sum, ENNReal.ofReal_sum_of_nonneg (fun i _ => Rat.cast_nonneg.mpr (nnfee w a u (reads i)))]
#print axioms active_eq
end
end Uniform2754.Compiler.Tape
