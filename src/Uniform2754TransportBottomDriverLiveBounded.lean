import Uniform2754TransportBottomDriverLiveCases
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

theorem nothing (v : Answer) : ¬ atMark w a u (sz:=sz) v none := by simp [atMark]

theorem stopped_pay (endrun : ∀ t, run (config game) ((V t).proj (original (w.build a u))
    frame pg es rel).player n L init = pure init)
    (empty : ∀ t, (V t).prefixOf (original (w.build a u)) frame
      (fun z => digestAt init.core z.1 z.2) (signedAt init.core) n pg es rel L = []) :
    pathAvg w a u pg game C L es rel init past V ≤ reserve X n (past ∨ seen init) := by
  unfold pathAvg
  rw [←avg_const (fair n) (reserve X n _)]
  apply avg_mono
  intro t
  unfold path EV
  rw [endrun,expectedValue_pure,empty]
  have h : 0 ≤ floorQ * n := mul_nonneg floor_nonneg (Nat.cast_nonneg _)
  simp only [finalPay,List.getElem?_nil,atFee,feeAt,Rat.cast_zero,ENNReal.ofReal_zero,
    sum_const_zero,zero_add,nothing,exists_false,or_false,reserve]
  split
  · unfold fullCost
    apply ENNReal.one_le_ofReal.mpr
    rw [← Rat.cast_one, Rat.cast_le]
    exact le_add_of_nonneg_left h
  exact bot_le
#print axioms stopped_pay
theorem bounded (quiet : game.oth = pure false) (n : ℕ) : Bounded w a u game C n (sz:=sz) := by
  induction n with
  | zero =>
    intro t L es rel init past V _
    apply stopped_pay
    · intro d
      cases ((V d).proj (original (w.build a u)) frame t es rel).player <;> rw [run] <;> simp
    exact fun _ => rfl
  | succ n ih =>
    intro t L es rel init past U ok
    cases t with
    | done => exact stopped_pay w a u _ game C L es rel init past U (fun _ => rfl) (fun _ => rfl)
    | ask q k =>
      cases e : frame q with
      | none => exact other_bound w a u game C L es rel init past U quiet ih ok q k e
      | some p =>
        rcases p with ⟨x,m⟩
        exact hash_bound w a u game C L es rel init past U ih ok q k e
    | sign m k =>
      cases L with
      | zero => exact stopped_pay w a u _ game C 0 es rel init past U (fun _ => rfl) (fun _ => rfl)
      | succ L => exact issue_bound w a u game C L es rel init past U ih ok m k
#print axioms bounded
end
end Uniform2754.Compiler.Tape
