import Uniform2754TransportBottomDriverLiveSwap
import Uniform2754TransportBottomDriverLivePath
import Alias29ColumnHiddenCarry
namespace Uniform2754.Compiler.Tape
noncomputable section
open ShrincsGolf
open Uniform2754.Menu (Answer Label)
open Uniform2754.Menu.Transport (original)
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open scoped Classical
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
end
noncomputable section
open ShrincsGolf
open Uniform2754.Menu (Answer Label)
open Uniform2754.Menu.Transport (original)
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open scoped Classical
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
abbrev States (sz : Sizes) (K : Type) := List (RunState sz (K × Coord))

def atFee (s : Snapshot sz K) := ENNReal.ofReal (feeAt w a u s:ℝ)
def atMark (z : Answer) (s : Snapshot sz K) :=
  ∃ q, s.bind (observation w a u (gate w)) = some q ∧ protectedHit w a q z
def finalPay (y : State) (l : States sz K) :=
  (∑ i : Fin n, atFee w a u l[i.val]?) +
  (if (past ∨ ∃ i, atMark w a u (d i) l[i.val]?) ∨ seenMain game.covered C y then 1 else 0)

theorem final_front (z : Answer) (t : Raw sz Bool) (y : State) (l : States sz K) :
    front t es rel (finalPay w a u (put z d) game C past) y l =
      atFee w a u (some ((t,es),rel)) + finalPay w a u d game C
        (past ∨ atMark w a u z (some ((t,es),rel))) y l := by
  unfold front finalPay
  rw [Fin.sum_univ_succ]
  simp only [put,Fin.val_zero,Fin.val_succ,List.getElem?_cons_zero,List.getElem?_cons_succ,
    Fin.cons_zero,Fin.cons_succ,add_assoc]
  congr 1
  congr 1
  have aux {p q : Prop} {a : Decidable p} {b : Decidable q} (h : p ↔ q) :
      @ite ℝ≥0∞ p a 1 0 = @ite ℝ≥0∞ q b 1 0 := by
    have he := propext h
    subst q
    rw [Subsingleton.elim a b]
  apply aux
  simp only [Fin.exists_fin_succ,put,Fin.cons_zero,Fin.cons_succ,Fin.val_zero,Fin.val_succ,
    List.getElem?_cons_zero,List.getElem?_cons_succ,or_assoc]
end
noncomputable section
open ShrincsGolf
open Uniform2754.Menu (Answer Label)
open Uniform2754.Menu.Transport (original)
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open scoped Classical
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

variable {x : ℚ} (lo : floorQ ≤ x) (hi : x ≤ 1)
def fullCost (_x : ℚ) (n : ℕ) := ENNReal.ofReal ((floorQ*n + 1:ℚ):ℝ)
def reserve (x : ℚ) (n : ℕ) (p : Prop) := if p then fullCost x n else allowance x n
include lo hi in
theorem full_eq (n : ℕ) : fullCost x n = allowance x n + unused x n := by
  rw [budget_split lo hi,add_assoc,unused,
    (Counter92.weights (sub_nonneg.mpr lo) (show x-floorQ ≤ 1 by linarith [floor_nonneg]) n).1]
  unfold fullCost
  rw [Rat.cast_add, ENNReal.ofReal_add (Rat.cast_nonneg.mpr (mul_nonneg floor_nonneg (Nat.cast_nonneg _)))
    (by simp),Rat.cast_one,ENNReal.ofReal_one]
include lo hi in
theorem reserve_le (n : ℕ) (p : Prop) : reserve x n p ≤ fullCost x n := by
  rw [reserve,full_eq lo hi]
  split
  · exact le_rfl
  exact le_self_add
theorem full_add (x : ℚ) (n : ℕ) :
    ENNReal.ofReal (floorQ : ℝ) + fullCost x n = fullCost x (n+1) := by
  unfold fullCost
  rw [←ENNReal.ofReal_add (Rat.cast_nonneg.mpr floor_nonneg)
    (Rat.cast_nonneg.mpr (by have := floor_nonneg; positivity)),←Rat.cast_add]
  congr 2
  push_cast
  ring
include lo hi in
theorem local_add (small : Menu.c ≤ x) (n : ℕ) :
    ENNReal.ofReal (Menu.Transport.Probe.ceiling:ℝ) + allowance x n +
      unused x n * ENNReal.ofReal (Menu.m:ℝ) ≤ allowance x (n+1) := by
  have a := decay x lo hi
  have hn : 0 ≤ (1-(x-floorQ))^n := pow_nonneg a.1 _
  have he := Menu.exact_limits.2.2
  have cf : 0 ≤ Menu.Transport.Probe.ceiling :=
    div_nonneg Menu.exact_limits.1 (sub_pos.mpr Menu.exact_limits.2.1).le
  unfold Stopped.allowance unused tailWeight
  rw [←ENNReal.ofReal_mul (Rat.cast_nonneg.mpr hn),
    ←ENNReal.ofReal_add (Rat.cast_nonneg.mpr cf) (Rat.cast_nonneg.mpr (bounds lo hi n).1),
    ←ENNReal.ofReal_add (add_nonneg (Rat.cast_nonneg.mpr cf) (Rat.cast_nonneg.mpr (bounds lo hi n).1))
      (mul_nonneg (Rat.cast_nonneg.mpr hn) (Rat.cast_nonneg.mpr Menu.exact_limits.1)),
    ← Rat.cast_mul,←Rat.cast_add,←Rat.cast_add]
  apply ENNReal.ofReal_le_ofReal
  apply Rat.cast_le.mpr
  have h1 : Menu.Transport.Probe.ceiling ≤ floorQ := he.1
  have h2 : Menu.Transport.Probe.ceiling + Menu.m ≤ x := le_trans he.2.1 small
  have ht : (1-(x-floorQ))^n ≤ 1 := pow_le_one₀ a.1 a.2
  unfold Stopped.cost
  rw [pow_succ,Nat.cast_add,Nat.cast_one]
  linear_combination (1-(1-(x-floorQ))^n) * h1 + (1-(x-floorQ))^n * h2
end
end Uniform2754.Compiler.Tape
