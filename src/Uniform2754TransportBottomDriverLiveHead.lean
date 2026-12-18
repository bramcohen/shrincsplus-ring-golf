import Uniform2754TransportBottomDriverLiveSwap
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

def put (v : Answer) (d : Tape n) : Tape (n+1) := Fin.cons v d
theorem avg_put (f : Tape (n+1) → ℝ≥0∞) :
    avg (fair (n+1)) f = avg singleDraw (fun z => avg (fair n) (fun t => f (put z t))) := by
  let e : Answer × Tape n ≃ Tape (n+1) := {
    toFun := fun p => put p.1 p.2
    invFun := fun t => (t 0,fun i => t i.succ)
    left_inv := by intro p; simp [put]
    right_inv := by intro t; funext i; cases i using Fin.cases <;> simp [put] }
  have card : Fintype.card (Tape (n+1)) = 2^256 * Fintype.card (Tape n) := by
    rw [←Fintype.card_congr e,Fintype.card_prod,Fintype.card_fin]
  have wt (t : Tape (n+1)) (s : Tape n) (x : Answer) :
      (fair (n+1)).wt t = (fair n).wt s * singleDraw.wt x := by
    simp only [fair,singleDraw,card,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_inv_rev]
  unfold avg
  rw [←Equiv.sum_comp e,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro z _
  rw [sum_mul]
  apply sum_congr rfl
  intro t _
  rw [wt _ t z,Rat.cast_mul,ENNReal.ofReal_mul (Rat.cast_nonneg.mpr ((fair n).pos t)),mul_assoc]
  rfl

theorem avg_plus (μ : Law (Tape n)) (a : ℝ≥0∞) (f : Tape n → ℝ≥0∞) :
    avg μ (fun t => a + f t) = a + avg μ f := by rw [avg_add,avg_const]
#print axioms avg_put
end
end Uniform2754.Compiler.Tape
