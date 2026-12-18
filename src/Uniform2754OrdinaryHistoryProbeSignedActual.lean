import Uniform2754OrdinaryHistoryProbeSignedAverage
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired

variable {J X : Type} [Fintype J] [DecidableEq J] {w : Path} {p : X → Path}
    (j0 : J) (v : J → ℚ)
theorem tagApply (tot : ∑ j,v j=1) (f : Leaf w J → ℚ) (dark : ∀ j,f (none,j)=f (none,j0))
    (a : Account p w) :
    (∑ x,a.source j0 v x * f x) =
    ∑ x,frequency (entire w) p a.pool x * (∑ j,v j * f (x,j)) := by
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro x _
  cases x with
  | none =>
    simp only [Account.source,Signed.tag,Signed.conditional,if_true,dark,←sum_mul,tot,one_mul]
    simp
  | some r =>
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    simp [Account.source,Signed.tag,Signed.conditional,mul_assoc]

theorem frequencyApply (g : Report (entire w) → ℚ) (U : Finset X) :
    (∑ x,frequency (entire w) p U x * g x) =
    ∑ z ∈ U ×ˢ (univ : Finset PhysicalRanks.Column),
      g (report (entire w) (p z.1) z.2)/1020 := by
  simp only [frequency,←sum_boole,sum_div,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  rw [sum_eq_single (report (entire w) (p z.1) z.2)]
  · simp;ring
  · intro x _ hx
    simp [Ne.symm hx]
  simp

theorem sourceEval (tot : ∑ j,v j=1) (f : Leaf w J → ℚ) (dark : ∀ j,f (none,j)=f (none,j0))
    (a : Account p w) :
    (∑ x,a.source j0 v x * f x) =
    ∑ z ∈ a.pool ×ˢ (univ : Finset PhysicalRanks.Column),
      (∑ j,v j * f (report (entire w) (p z.1) z.2,j))/1020 :=
  (tagApply j0 v tot f dark a).trans (frequencyApply _ _)
#print axioms sourceEval
end Seam
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
