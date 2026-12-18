import Uniform2754TransportBottomDriverLiveCost
import Uniform2754TransportBottomDriverMiddleReadout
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
variable (other : Tape n → CoreState → Prop) (fee : Tape n → CoreState → ℚ)
    (game : Game _root_.Alias29.Digest.Answer) (row : Row) (L : ℕ)
def joinedReward (t : Tape n) : Reward Message _root_.Alias29.Digest.Answer where
  hit y := other t y ∨ (middleReward w a u draw pg g t c).hit y
  fee y := (middleReward w a u draw pg g t c).fee y + ENNReal.ofReal (fee t y:ℝ)
def activeSide (b e : List _root_.Alias29.Digest.Answer) (t : Tape n) (s : State) :=
  seenMain game.covered (b++e) s ∨ other t {s.core with otherBad := false}
def activeFee (t : Tape n) (s : State) := fee t {s.core with otherBad := false}
def players (t : Tape n) :=
  ((wrapped w a u draw g t c).project (original (w.build a u)) pg [] (fun _ => false)).player
local notation "AA" => players w a u draw pg g c (n:=n)
local notation "RR" => joinedReward w a u draw pg g c other fee
def ByLists : Prop := ∀ b e : List _root_.Alias29.Digest.Answer, b.length = L → e.length = row.cap →
  Nonempty (LiveData w a u draw pg g c (config game) L (initSt b e) (price game (b++e))
    (activeSide other game b e) (activeFee fee))

theorem fixed_lists (safe : pg.Safe L)
    (proof : ByLists w a u draw pg g c other fee game row L) :
    FixedLists (fair n) game AA n L row RR := by
  intro b e hb he
  obtain ⟨p⟩ := proof b e hb he
  have low : Menu.c ≤ price game (b++e) :=
    le_trans (show Menu.c ≤ Alt131.c by decide +kernel) (le_max_left _ _)
  obtain ⟨lo,hi,_⟩ := rates game (b++e)
  have z := shown_cost w a u draw pg g c (config game) L (initSt b e) (price game (b++e))
    (activeSide other game b e) (activeFee fee) p low safe lo hi
  refine le_trans ?_ z
  apply avg_mono
  intro t
  apply expectedValue_mono
  intro y
  simp only [Stopped.Reader.active,shown,joinedReward,activeFee,activeSide]
  refine add_le_add ?_ le_rfl
  have aux {p q : Prop} {a : Decidable p} {b : Decidable q} (h : p ↔ q) :
      @ite ℝ≥0∞ p a 1 0 ≤ @ite ℝ≥0∞ q b 1 0 := by
    cases a <;> cases b <;> simp_all only [iff_true,iff_false,not_true_eq_false,iff_self,not_false_eq_true] <;> first | exact le_rfl | tauto
  exact aux or_assoc.symm

theorem live_averaged (safe : pg.Safe L)
    (proof : ByLists w a u draw pg g c other fee game row L)
    (dd : ProbComp (Option _root_.Alias29.Digest.Answer))
    (eq : 𝒮[accDist (config game)] = 𝒮[dd]) :
    avg (fair n) (fun t => tables game dd (AA t) n L (RR t)) ≤
      avg (fair n) (posted game AA n L row) :=
  averaged _ _ _ _ _ _ _ _ eq (fixed_lists w a u draw pg g c other fee game row L safe proof)
#print axioms live_averaged
end
end Uniform2754.Compiler.Tape
