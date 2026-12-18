import Uniform2754TransportBottomDriverOuterServiceProbe
namespace Uniform2754.Compiler.Tape
open ShrincsGolf OracleComp OracleSpec
open _root_.Alias29.Contest
open Uniform2754.Menu (Label Extra)
open Uniform2754.Menu.Transport
set_option linter.constructorNameAsVariable false
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Uniform2754.Menu.Transport.QueueSite.Layout.Bottom.Active
open Uniform2754.Calls (Width)
open Uniform2754.Calls.Wire (Place)
open Short2755.Primary.RootGame.Alias29.External.Projection (Coins execute)
open scoped Classical
open Finset
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 9000
set_option exponentiation.threshold 10000
set_option backward.isDefEq.respectTransparency false
open Short2755 Short2755.Primary Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29.External
open Projection Stopped Stopped.Reader
open _root_.Alias29.TableRun
open Windows RateAudit Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp.EvalDist
open scoped ENNReal
namespace Outer
namespace Joint
namespace Services
variable {sz : Sizes} {n : ℕ} (R : Table) (c : Common sz) (ss : Place → Spec sz)
    (d : Tape n) (b : Table)
def loss (U : Table) := Adaptive.loss (bits c ss) (family c ss d) b d (fun _ => U)
def price (U : Table) (i : Fin n) := Adaptive.price (bits c ss) (family c ss d) b d (fun _ => U) i
variable (r : Place → Table) (hr : ∀ p l, ¬LocalKey l → r p l = R l)
theorem choose_eq {P Q : Prop} [Decidable P] [Decidable Q] (a b : ℚ) (e : P ↔ Q) :
    (if P then a else b) = (if Q then a else b) := by
  by_cases h : P
  · rw [if_pos h,if_pos (e.mp h)]
  rw [if_neg h,if_neg (mt e.mpr h)]
theorem loss_congr {P : Type} [Fintype P] [DecidableEq P] (ok : P → Finset Table)
    (z : P → (P → Table) → Config) (u v : P → Table)
    (he : ∀ p, Adaptive.Contains ok z b d p u ↔ Adaptive.Contains ok z b d p v) :
    Adaptive.loss ok z b d u = Adaptive.loss ok z b d v := by
  unfold Adaptive.loss
  exact choose_eq _ _ (exists_congr he)
theorem price_congr {P : Type} [Fintype P] [DecidableEq P] (ok : P → Finset Table)
    (z : P → (P → Table) → Config) (u v : P → Table) (i : Fin n)
    (he : ∀ p, Adaptive.debit ok z b d p u i ↔ Adaptive.debit ok z b d p v i) :
    Adaptive.price ok z b d u i = Adaptive.price ok z b d v i := by
  unfold Adaptive.price
  exact choose_eq _ _ (exists_congr he)
include hr
theorem loss_eq : loss c ss d b (readAll r) = Adaptive.loss (bits c ss) (family c ss d) b d r := by
  refine loss_congr d b (bits c ss) (family c ss d) (fun _ => readAll r) r ?_
  intro p
  exact transport R c ss d b r hr (fun z T => 1 ≤ z.guesses d T)
      (fun z _ _ eq ext same => active_eq d z eq ext same) p
theorem price_eq (i : Fin n) : price c ss d b (readAll r) i =
    Adaptive.price (bits c ss) (family c ss d) b d r i := by
  refine price_congr d b (bits c ss) (family c ss d) (fun _ => readAll r) r i ?_
  intro p
  exact transport R c ss d b r hr (fun z T => ∃ a, Adaptive.probe d z T i a)
      (fun z _ _ eq ext same => request_eq d z eq ext same i) p
#print axioms loss_eq
#print axioms price_eq
omit hr in
theorem charge (k : Place → Prop) :
    let S := accepted R c ss k
    (∑ U ∈ S, loss c ss d b U) / S.card ≤ (∑ U ∈ S, ∑ i, price c ss d b U i) / S.card := by
  refine le_trans (physical R c ss k (loss c ss d b)).le ?_
  refine le_trans ?_ (physical R c ss k (fun U => ∑ i, price c ss d b U i)).ge
  refine le_trans ?_ (le_trans (loaded c ss d R b k) ?_)
  · apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply sum_le_sum
    intro u hu
    simp only [rows,band,mem_filter,surroundings_mem] at hu
    exact (loss_eq R c ss d b u hu.2).le
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply sum_le_sum
  intro u hu
  simp only [rows,band,mem_filter,surroundings_mem] at hu
  exact sum_le_sum (fun i _ => (price_eq R c ss d b u hu.2 i).ge)
#print axioms charge
end Services
end Joint
end Outer
end
end Uniform2754.Compiler.Tape
