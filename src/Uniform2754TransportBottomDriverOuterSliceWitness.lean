import Uniform2754TransportBottomDriverOuterSliceApply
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
section
local instance eqDec (X : Type) : DecidableEq X := Classical.typeDecidableEq X
variable {A M : Type} [Fintype A] [Nonempty A] [Fintype M]
def fiber (m : A → M) (k : M) := univ.filter (fun a => m a = k)
def weight (m : A → M) := project (counting A) m
omit [Nonempty A] in
theorem project_ev (μ : Law A) (m : A → M) (f : M → ℚ) :
    (project μ m).ev f = μ.ev (fun a => f (m a)) := by
  simp only [Law.ev,project,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [sum_eq_single (m a)]
  · simp
  · intro k _ ne
    simp [Ne.symm ne]
  · simp
theorem mask_mean (m : A → M) (f : A → ℚ) :
    (counting A).ev f = (weight m).ev fun k => (∑ a ∈ fiber m k, f a) / (fiber m k).card := by
  rw [weight,project_ev,counting_ev,counting_ev]
  congr 1
  have bykey (g : A → ℚ) : (∑ a, g a) = ∑ k, ∑ a ∈ fiber m k, g a := by
    simp only [fiber,sum_filter]
    rw [sum_comm]
    simp
  rw [bykey f,bykey (fun a => (∑ t ∈ fiber m (m a), f t) / (fiber m (m a)).card)]
  apply sum_congr rfl
  intro k _
  by_cases h : (fiber m k).Nonempty
  · have hp : (0:ℚ) < (fiber m k).card := Nat.cast_pos.mpr (card_pos.mpr h)
    symm
    calc
      _ = ∑ _a ∈ fiber m k, (∑ t ∈ fiber m k, f t) / (fiber m k).card := by
        apply sum_congr rfl
        intro a ha
        rw [(mem_filter.mp ha).2]
      _ = _ := by rw [sum_const,nsmul_eq_mul,mul_div_cancel₀ _ hp.ne']
  · rw [not_nonempty_iff_eq_empty.mp h]
    simp
end

variable {M I : Type} [Fintype M] [Fintype I] {Q : ℕ}
def charge (m : Table → M) (f : Table → ℚ) (k : M) :=
  (∑ t ∈ fiber m k, f t) / (fiber m k).card
theorem mass_le (m : Table → M) (f : Table → ℚ) (k : M)
    (μ : Law I) (b : I → Model Q)
    (same : ∀ i, (b i).cfg.good = fiber m k)
    (norm : ∀ i, (b i).mass = (b i).cfg.good.card)
    (cover : ∀ t ∈ fiber m k, f t ≤ μ.ev (fun i => (b i).reward t)) :
    charge m f k ≤ μ.ev (fun i => (b i).amount) := by
  unfold charge
  refine (div_le_div_of_nonneg_right (sum_le_sum cover) (Nat.cast_nonneg _)).trans_eq ?_
  simp only [Law.ev,Model.amount,norm,same]
  rw [sum_comm]
  simp only [sum_div,mul_div_assoc,mul_sum]
#print axioms mass_le
theorem filter_eq {m : Table → M} {k : M} {z : Config}
    (bit : ∀ T, m T = k ↔ ∃ out, z.actual T z.fuel out) : z.good = fiber m k := by
  ext T
  simp only [fiber,Config.good,successes,mem_filter,mem_univ,true_and]
  exact (bit T).symm

theorem table_mean (m : Table → M) (f : Table → ℚ) :
    (counting Table).ev f = (weight m).ev (charge m f) := mask_mean m f
end Joint
end Outer
end
end Uniform2754.Compiler.Tape
