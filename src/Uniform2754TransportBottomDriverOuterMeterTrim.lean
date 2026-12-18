import Uniform2754TransportBottomDriverOuterMeterActual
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
def excess (b : Table) :=
  max 0 (loss c ss d b U + premium c ss Q U d tag - 1)
def remaining (b : Table) :=
  (if 1 ≤ loss c ss d b U + premium c ss Q U d tag then 0 else fee U d) -
    excess c ss Q U d tag b
theorem cheaper (b : Table) (nn : 0 ≤ fee U d) : remaining c ss Q U d fee tag b ≤ fee U d := by
  apply le_trans (sub_le_self _ (le_max_left _ _))
  split
  · exact nn
  exact le_rfl
theorem exact_pay (b : Table) (a : SignalEvents c ss Q sk oracle S f fee tag)
    (e : U ∈ S) (g : V ∈ S) (cp : Coupled c ss U d V) :
    f V ≤ loss c ss d b U + premium c ss Q U d tag + remaining c ss Q U d fee tag b := by
  let p := loss c ss d b U + premium c ss Q U d tag
  change f V ≤ p + ((if 1 ≤ p then 0 else fee U d) - max 0 (p-1))
  by_cases h : 1 ≤ p
  · have cap : f V ≤ 1 := by
      by_cases pos : 0 < f V
      · exact (a.positive V g pos).1
      exact (le_of_not_gt pos).trans zero_le_one
    rw [if_pos h,max_eq_right (sub_nonneg.mpr h)]
    linarith only [cap]
  rw [if_neg h,max_eq_left (sub_nonpos.mpr (le_of_not_ge h)),sub_zero]
  exact inclusive c ss Q sk oracle U d V S f fee tag b a e g cp
theorem signal_trim (b : Table) (a : SignalEvents c ss Q sk oracle S f fee tag)
    (op : Exchange.OpenOn S (fun T => assignment c ss T (Q-2))) :
    (∑ T ∈ S, f T) ≤ ∑ T ∈ S, (fair (Q-2)).ev
      (fun t => loss c ss t b T + premium c ss Q T t tag + remaining c ss Q T t fee tag b) := by
  refine averageCompare S (fun T => assignment c ss T (Q-2)) op f
    (fun T t => loss c ss t b T + premium c ss Q T t tag + remaining c ss Q T t fee tag b) ?_
  intro T e t W g same copied
  exact exact_pay c ss Q sk oracle T t W S f fee tag b a e g ⟨same,copied⟩
def net (b : Table) (T : Table) := (fair (Q-2)).ev (fun t => remaining c ss Q T t fee tag b)
theorem trimmed (b R : Table) (k : Mask)
    (a : SignalEvents c ss Q sk oracle (accepted R c ss k) f fee tag) :
    let A := accepted R c ss k
    (∑ T ∈ A, (f T - net c ss Q fee tag b T)) ≤ ∑ T ∈ A, (fair (Q-2)).ev (fun t => bill c ss Q T t tag b) := by
  intro A
  have h := signal_trim c ss Q sk oracle A f fee tag b a (opened c ss R k (Q-2))
  rw [sum_sub_distrib,sub_le_iff_le_add]
  simp only [RootGame.add,sum_add_distrib] at h
  refine h.trans (add_le_add ?_ le_rfl)
  unfold bill
  simp only [RootGame.add,sum_add_distrib]
  refine add_le_add ?_ le_rfl
  rw [←commuteEv,←commuteEv]
  apply RootGame.mono
  intro t
  exact recover A (loss c ss t b) (fun T => ∑ i, price c ss t b T i) (charge R c ss t b k)
#print axioms trimmed
end Services
end Joint
end Outer
end
end Uniform2754.Compiler.Tape
