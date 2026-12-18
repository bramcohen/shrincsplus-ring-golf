import Uniform2754TransportBottomDriverOuterServiceBill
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
variable {sz : Sizes} (c : Common sz) (ss : Place → Spec sz) (Q : ℕ)
    (sk : SecretKey) (oracle : Table → Hash)
    (U : Table) (d : Tape (Q-2)) (V : Table)

variable (S : Finset Table) (f : Table → ℚ) (fee : Table → Tape (Q-2) → ℚ)
    (tag : Table → Tape (Q-2) → Prop)
def premium : ℚ := flag (tag U d ∨ alive c ss U d (Q-2) ≠ 1)
def bill (b : Table) : ℚ := (∑ i, price c ss d b U i) + premium c ss Q U d tag
structure SignalEvents : Prop where
  nn : ∀ T ∈ S, ∀ t, 0 ≤ fee T t
  positive : ∀ T ∈ S, 0 < f T → f T ≤ 1 ∧ Passed c ss Q sk oracle T
  outside : ∀ T ∈ S, ∀ t, ∀ W ∈ S, Coupled c ss T t W → ¬tag T t →
    fee T t < f W → OutsideOK c ss T t sk (oracle W)
  terminal : ∀ T ∈ S, ∀ t, ∀ W ∈ S, Coupled c ss T t W → ¬tag T t →
    fee T t < f W → Certified c ss Q sk oracle T t W → False
theorem inclusive (b : Table) (a : SignalEvents c ss Q sk oracle S f fee tag)
    (e : U ∈ S) (g : V ∈ S) (cp : Coupled c ss U d V) :
    f V ≤ loss c ss d b U + premium c ss Q U d tag + fee U d := by
  have lo := low_input c ss Q U d b
  have nn := a.nn U e d
  unfold premium flag
  by_cases good : f V ≤ fee U d
  · apply good.trans
    apply le_add_of_nonneg_left
    apply add_nonneg lo
    split <;> decide
  have high := lt_of_not_ge good
  obtain ⟨hi,win⟩ := a.positive V g (nn.trans_lt high)
  split
  · exact (hi.trans (le_add_of_nonneg_left lo)).trans (le_add_of_nonneg_right nn)
  rename_i neg
  have out := a.outside U e d V g cp (not_or.mp neg).1 high
  by_cases calm : quiet c ss U d b
  · exact (a.terminal U e d V g cp (not_or.mp neg).1 high
      (certify c ss Q sk oracle U d V (finish c ss Q sk oracle U d V b cp win calm out)
        (not_not.mp (not_or.mp neg).2))).elim
  unfold quiet at calm
  rw [not_not.mp calm,add_zero]
  exact hi.trans (le_add_of_nonneg_right nn)
#print axioms inclusive
end Services
end Joint
end Outer
end
end Uniform2754.Compiler.Tape
