import Uniform2754TransportBottomDriverOuterPositionPair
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
variable {P A : Type} [Fintype P] [DecidableEq P] [Fintype A] [Nonempty A]
theorem conditional (ok : P → Finset A) (k : P → Prop) (u v : (P → A) → ℚ)
    (h : (counting (P → A)).ev (only ok k u) ≤ (counting (P → A)).ev (only ok k v)) :
    (∑ r ∈ fiber (vector ok) k, u r) / (fiber (vector ok) k).card ≤
      (∑ r ∈ fiber (vector ok) k, v r) / (fiber (vector ok) k).card := by
  have eq (f : (P → A) → ℚ) : (counting (P → A)).ev (only ok k f) =
      (∑ r ∈ fiber (vector ok) k, f r) / Fintype.card (P → A) := by
    rw [counting_ev]
    simp only [fiber,sum_filter,only]
    congr 1
    apply sum_congr rfl
    intro r _
    by_cases h : vector ok r = k <;> simp [h]
  rw [eq,eq] at h
  exact div_le_div_of_nonneg_right
    ((div_le_div_iff_of_pos_right (Nat.cast_pos.mpr Fintype.card_pos)).mp h) (Nat.cast_nonneg _)
#print axioms conditional
section
variable {Q : ℕ} (ok : P → Finset Table) (z : P → (P → Table) → Charge Q)
    (blank : Table) (fallback : (P → Table) → Fin (Q-2) → Action.Pair)
def jointBill (rest : (P → Table) → ℚ) (r : P → Table) :=
  (∑ i, (selected ok z blank fallback r i).input) + rest r
theorem billed (k : P → Prop) (aligned : Aligned ok z)

    (event rest : (P → Table) → ℚ)
    (cover : ∀ r, vector ok r = k → event r ≤ (∑ p, localCost ok z blank p r) +
      (∑ i, foreignRent ok z blank fallback r i) + rest r)
    (distinct : ∀ r, Function.Injective (fun p => (fixed z blank p r).pos))
    (agree : ∀ r, vector ok r = k → Coherent ok z blank r) :
    (∑ r ∈ fiber (vector ok) k, event r) / (fiber (vector ok) k).card ≤
      (∑ r ∈ fiber (vector ok) k, jointBill ok z blank fallback rest r) / (fiber (vector ok) k).card := by
  let extra := fun r => (∑ i, foreignRent ok z blank fallback r i) + rest r
  have b := paid ok z blank k aligned (fun r => event r - extra r)
    (fun r h => sub_le_iff_le_add.mpr (by simpa only [extra,add_assoc] using cover r h)) distinct agree
  apply conditional
  have eq (f : (P → Table) → ℚ) :
      (counting (P → Table)).ev (only ok k (fun r => f r - extra r)) =
        (counting (P → Table)).ev (only ok k f) - (counting (P → Table)).ev (only ok k extra) := by
    simp only [Law.ev,←sum_sub_distrib]
    apply sum_congr rfl
    intro r _
    by_cases h : vector ok r = k <;> simp [only,h,mul_sub]
  rw [eq] at b
  refine (sub_le_iff_le_add.mp b).trans_eq ?_
  rw [←RootGame.add]
  apply congrArg (counting (P → Table)).ev
  funext r
  by_cases h : vector ok r = k
  · simp only [only,h,if_true,extra,jointBill,←splitPrice,sum_add_distrib,add_assoc]
  simp [only,h]
#print axioms billed
end
end Joint
end Outer
end
end Uniform2754.Compiler.Tape
