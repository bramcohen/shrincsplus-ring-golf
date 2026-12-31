import Alias29ContactsFirstAll
import Uniform2752FinalPDiagLemmas
set_option autoImplicit false
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Contacts PhysicalRanks Paths RateAudit Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 11000
theorem ordDiag_le_half (p : Block) :
  Draw2754P.ordDiag p ≤ (∑ w, p.pre.x w * p.pre.m w)/2 := by
 have amt : ∀ i, p.pre.amount (fun _ => 0) i = ∑ w, p.pre.x w * p.pre.g w i := by
  intro i
  simp [Prefix.amount]
 have nn : ∀ i, 0 ≤ ∑ w, p.pre.x w * p.pre.g w i :=
  fun i => sum_nonneg fun w _ => mul_nonneg (p.pre.pos w) (p.pre.obs w i)
 unfold Draw2754P.ordDiag
 refine (RootGame.mono p.μ (g := fun i => (1/2) * ∑ w, p.pre.x w * p.pre.g w i) (fun i => ?_)).trans ?_
 · rw [amt]
   exact le_trans (Draw2754P.DiagLemmas.diagAt_le_half (by decide +kernel) (nn i)) (by linarith)
 rw [RootGame.mul, interchange p.μ (fun w c => p.pre.x w * p.pre.g w c)]
 have e : ∀ w, p.μ.ev (fun c => p.pre.x w * p.pre.g w c) ≤ p.pre.x w * p.pre.m w := by
  intro w
  rw [RootGame.mul]
  exact mul_le_mul_of_nonneg_left (p.pre.first w) (p.pre.pos w)
 have := sum_le_sum fun w (_ : w ∈ univ) => e w
 linarith
#print axioms ordDiag_le_half
end
end Short2755.Primary.RootGame.Alias29.Reentry
