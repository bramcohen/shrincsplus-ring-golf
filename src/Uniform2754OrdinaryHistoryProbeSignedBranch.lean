import Uniform2754OrdinaryHistoryProbeSignedGuard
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

def incoming (x : Site) (b : Bool) : Site := ⟨(x.val+1024+b.toNat)%2049,by omega⟩
def trace : List Bool → ℕ → Site → ℕ → Site
  | [],_,x,_ => x
  | b::ys,t,x,i => if t=i then incoming x b else trace ys (t+1) (step x b) i

theorem alternate {x y : Site} {b : Bool} (ne : y≠x) (p : Pair y (step x b)) :
    y=incoming x b ∧ AliasSite y x := by
  obtain ⟨c,q⟩ : ∃ c, step y c = step x b := by
    rcases p with e|e
    · exact ⟨false,e.symm⟩
    · exact ⟨true,e.symm⟩
  have k : c ≠ b := by intro e;subst c;exact ne (singleStep q)
  refine ⟨Fin.ext ?_,aliasNeeded ne q⟩
  have v : Geometry.same y.val ((x.val:ℤ)+1024+b.toNat) := by
    apply (otherParent (bitNat b)).mp
    rw [show 1-(b.toNat:ℤ) = c.toNat by cases c <;> cases b <;> simp_all]
    exact eqChild _ _ _ _ q
  unfold Geometry.same at v
  change y.val=(x.val+1024+b.toNat)%2049
  omega

variable {a w : Path} {t : ℕ} {x : Site}
theorem branchStep {b : Bool} (lo : 36≤t)
    (r : reaches (w.site 36).val (t-36) x.val) :
    reaches (w.site 36).val (t+1-36) (step x b).val := by
  rw [show t+1-36=t-36+1 by omega,oneStep]
  exact ⟨_,_,r,bitNat b,by simp [child,step,Geometry.same]⟩

theorem branchTrigger (ys : List Bool) (lo : 36≤t)
    (r : reaches (w.site 36).val (t-36) x.val)
    (miss : a.site t≠x) (hit : branchHit (unitTape a) () ys t x) :
    ∃ i, t ≤ i ∧ i < t+ys.length ∧ frontier w (i-36) (a.site i) ∧
      a.site i=trace ys t x i := by
  induction ys generalizing t x with
  | nil => exact False.elim hit
  | cons b ys ih =>
    by_cases p : Pair (a.site t) (step x b)
    · obtain ⟨e,g⟩ := alternate miss p
      exact ⟨t,le_rfl,by simp,⟨_,r,g⟩,by simpa [trace] using e⟩
    have k : a.site (t+1) ≠ step x b := by
      intro e
      rw [a.follows] at e
      exact p (e ▸ pairStep _ _)
    rw [branchHit] at hit
    obtain ⟨i,l,u,f,e⟩ := ih (by omega) (branchStep lo r) k (hit.resolve_left p)
    exact ⟨i,by omega,by rw [List.length_cons];omega,f,by simpa [trace,show t≠i by omega] using e⟩
#print axioms branchTrigger
end Seam
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
