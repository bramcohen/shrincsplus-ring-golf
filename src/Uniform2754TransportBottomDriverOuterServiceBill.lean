import Uniform2754TransportBottomDriverOuterServiceFinish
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
variable {n : ℕ}
theorem averageCompare (S : Finset Table) (pick : Table → Exchange.Schedule Cell Menu.Answer n)
    (e : Exchange.OpenOn S pick) (f : Table → ℚ) (bill : Table → Tape n → ℚ)
    (cover : ∀ T ∈ S, ∀ d, ∀ V ∈ S,
      (∀ k, (∀ i, (pick T).key d i ≠ some k) → V k = T k) →
      (∀ i k, (pick T).key d i = some k → V k = d i) → f V ≤ bill T d) :
    (∑ T ∈ S, f T) ≤ ∑ T ∈ S, (fair n).ev (bill T) := by
  have h := Exchange.compare S pick e f (fun p => bill p.1 p.2) cover
  have positive : (0:ℚ) < Fintype.card (Tape n) := Nat.cast_pos.mpr Fintype.card_pos
  have a (T : Table) : (∑ _d : Tape n, f T) / (Fintype.card (Tape n):ℚ) = f T := by
    rw [sum_const,card_univ,nsmul_eq_mul,mul_div_cancel_left₀ _ positive.ne']
  have b := div_le_div_of_nonneg_right h positive.le
  rw [sum_div,sum_div] at b
  simp only [a] at b
  simp only [fair_ev]
  exact b
#print axioms averageCompare
end Services
namespace Services
variable {sz : Sizes} (c : Common sz) (ss : Place → Spec sz) (Q : ℕ)
    (sk : SecretKey) (oracle : Table → Hash)
    (U : Table) (d : Tape (Q-2)) (V : Table)

variable (S : Finset Table) (f : Table → ℚ) (fee : Table → Tape (Q-2) → ℚ)
structure Events : Prop where
  nn : ∀ T ∈ S, ∀ t, 0 ≤ fee T t
  positive : ∀ T ∈ S, 0 < f T → f T ≤ 1 ∧ Passed c ss Q sk oracle T
  outside : ∀ T ∈ S, ∀ t, ∀ W ∈ S, Coupled c ss T t W →
    fee T t < f W → OutsideOK c ss T t sk (oracle W)
  terminal : ∀ T ∈ S, ∀ t, ∀ W ∈ S, Coupled c ss T t W →
    fee T t < f W → Certified c ss Q sk oracle T t W → False
def feeMean (T : Table) := (fair (Q-2)).ev (fee T)
theorem amount (b : Table) (events : Events c ss Q sk oracle S f fee) (e : U ∈ S) (g : V ∈ S)
    (cp : Coupled c ss U d V) : f V ≤ combined c ss U d b + fee U d := by
  by_cases charged : f V ≤ fee U d
  · exact charged.trans (le_add_of_nonneg_left (low_both c ss Q U d b))
  have high := lt_of_not_ge charged
  have nn := events.nn U e d
  obtain ⟨hi,win⟩ := events.positive V g (nn.trans_lt high)
  by_cases small : combined c ss U d b < 1
  · exact (events.terminal U e d V g cp high
      (clean c ss Q sk oracle U d V b cp win (events.outside U e d V g cp high) small)).elim
  exact (hi.trans (le_of_not_gt small)).trans (le_add_of_nonneg_right nn)
theorem event_bound (b : Table) (events : Events c ss Q sk oracle S f fee)
    (op : Exchange.OpenOn S (fun T => assignment c ss T (Q-2))) :
    (∑ T ∈ S, f T) ≤ ∑ T ∈ S, (fair (Q-2)).ev (fun t => combined c ss T t b + fee T t) := by
  refine averageCompare S (fun T => assignment c ss T (Q-2)) op f
    (fun T t => combined c ss T t b + fee T t) ?_
  intro T e t W g same copied
  exact amount c ss Q sk oracle T t W S f fee b events e g ⟨same,copied⟩
theorem chargedBound (b R : Table) (k : Mask)
    (events : Events c ss Q sk oracle (accepted R c ss k) f fee)
    (x : ℚ) (hx : Menu.c ≤ x) (lo : floorQ ≤ x) (hi : x ≤ 1) :
    let A := accepted R c ss k
    (∑ T ∈ A, (f T - feeMean Q fee T)) ≤ A.card * cost x (Q-2) := by
  dsimp only
  have h := event_bound c ss Q sk oracle (accepted R c ss k) f fee b events (opened c ss R k (Q-2))
  simp only [RootGame.add,sum_add_distrib] at h
  rw [sum_sub_distrib,sub_le_iff_le_add]
  exact h.trans (add_le_add (joint_budget c ss b R k _ x hx lo hi) le_rfl)
#print axioms chargedBound
end Services
end Joint
end Outer
end
end Uniform2754.Compiler.Tape
