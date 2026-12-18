import Uniform2754TransportBottomDriverLiveExpose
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

theorem digest_move {Y : Type} (dist : ProbComp Y) (future : Y → State)
    (price_ok : ¬seen init → expectedValue dist (fun y => phi game.covered C (future y).core)
      ≤ ENNReal.ofReal (X:ℝ)) :
    expectedValue dist (fun y => reserve X n (past ∨ seen (future y))) ≤
      reserve X (n+1) (past ∨ seen init) := by
  obtain ⟨lo,hi,_⟩ := rates game C
  by_cases e : past ∨ seen init
  · rw [(show reserve X (n+1) (past ∨ seen init) = fullCost X (n+1) from if_pos e),←full_add]
    exact (expectedValue_le_of_le _ (fun y => reserve_le lo hi _ _)).trans (le_add_left le_rfl)
  rw [(show reserve X (n+1) (past ∨ seen init) = Stopped.allowance X (n+1) from if_neg e)]
  refine carry_step lo hi _ _ _ _ (price_ok (fun h => e (.inr h))) ?_
  intro y
  rw [reserve]
  split
  · rename_i a
    rw [full_eq lo hi]
    exact add_le_add le_rfl (le_mul_of_one_le_right bot_le
      (seenMainPay _ _ _ (a.resolve_left (fun h => e (.inl h)))))
  exact le_self_add
#print axioms digest_move
theorem fresh_move :
    atFee w a u (some ((pg,es),rel)) + avg singleDraw (fun z =>
      reserve X n (winNext w a u pg es rel past z ∨ seen init)) ≤ reserve X (n+1) (past ∨ seen init) := by
  obtain ⟨lo,hi,_⟩ := rates game C
  let st := ((pg,es),rel)
  have hfee : atFee w a u (some st) ≤ ENNReal.ofReal (Menu.Transport.Probe.ceiling:ℝ) := by
    apply ENNReal.ofReal_le_ofReal
    apply Rat.cast_le.mpr
    simp only [feeAt]
    split
    · exact le_rfl
    exact div_nonneg Menu.exact_limits.1 (sub_pos.mpr Menu.exact_limits.2.1).le
  have small : Menu.c ≤ X := le_trans (show Menu.c ≤ Alt131.c by decide +kernel) (le_max_left _ _)
  by_cases e : past ∨ seen init
  · rw [(show reserve X (n+1) (past ∨ seen init) = fullCost X (n+1) from if_pos e),← full_add]
    refine add_le_add (hfee.trans (ENNReal.ofReal_le_ofReal (Rat.cast_le.mpr Menu.exact_limits.2.2.1))) ?_
    rw [← avg_const singleDraw (fullCost X n)]
    exact avg_mono _ (fun _ => reserve_le lo hi _ _)
  rw [(show reserve X (n+1) (past ∨ seen init) = Stopped.allowance X (n+1) from if_neg e)]
  have key : ∃ q, ∀ z, atMark w a u z (some st) → protectedHit w a q z := by
    cases h : observation w a u (gate w) st with
    | none => exact ⟨default,by intro z; simp [atMark,h]⟩
    | some q => exact ⟨q,by intro z; simp [atMark,h]⟩
  obtain ⟨q,hq⟩ := key
  let f := fun z => ENNReal.ofReal (flag (protectedHit w a q z) : ℝ)
  have cap (z) : reserve X n (winNext w a u pg es rel past z ∨ seen init) ≤
      Stopped.allowance X n + unused X n * f z := by
    rw [reserve]
    split
    · rename_i hit
      have hm : atMark w a u z (some st) := by unfold winNext at hit; unfold st; tauto
      simp only [full_eq lo hi,f,flag,if_pos (hq z hm),Rat.cast_one,ENNReal.ofReal_one,mul_one,le_refl]
    exact le_self_add
  refine (add_le_add hfee (avg_mono singleDraw cap)).trans ?_
  rw [avg_add,avg_const]
  have eq : avg singleDraw (fun z => unused X n * f z) = unused X n * avg singleDraw f := by
    simp only [avg,mul_sum,mul_assoc]
  rw [eq,←add_assoc]
  exact (add_le_add le_rfl (mul_le_mul' le_rfl (average_flag w a q))).trans (local_add lo hi small n)
#print axioms fresh_move
end
end Uniform2754.Compiler.Tape
