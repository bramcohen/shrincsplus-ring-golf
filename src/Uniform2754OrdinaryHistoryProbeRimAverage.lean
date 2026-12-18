import Uniform2754OrdinaryHistoryProbeRimRate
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

namespace Rim
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.Tree
variable {a w : Path} {x y : Site} {n t i j : ℕ}

local instance : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {S R : Finset Probe} {U : Span} {X : Leaves}

variable {u : StampKey w}

variable {J : Type} [Fintype J] (v : J → ℚ) (ranks : Ranks J)
    {P Q : Finset Probe}

variable {N : Type} [Fintype N] (c : N → PhysicalRanks.Column) (j : N → J)



variable [DecidableEq J] (j0 : J)
variable {X T : Type} [DecidableEq N] [Fintype T] {p : X → Path}

theorem rateEq (tot : ∑ i,v i=1) (r : ℚ)
    (m : T → ℚ) (target : T → Path) (rho : T → Ranks J)
    (cols : T → N → PhysicalRanks.Column) (js : T → N → J)
    (menu : T → Finset Probe) (need : ∀ t,∀ q ∈ menu t,required q)
    (C : ∀ t,N → Center.Row p (target t)) (k : ℕ) :
    Signed.mix (List.replicate k (1-2048*r,2048*r))
      (fun i => ∑ t,∑ b,m t * Center.total (C t) *
        moment j0 v (recorded (target t) (rho t) (menu t))
          (Center.rest (rho t) (menu t) (cols t) (js t) (target t) b) i) 0 =
      ∑ t,m t * Center.total (C t) * paired (target t) (menu t)
        (rateValue v (rho t) (cols t) (js t) r (target t) k) := by
  have h := mixSum (T:=T × (N → Center.Word)) (List.replicate k (1-2048*r,2048*r))
    (fun z => m z.1 * Center.total (C z.1))
    (fun z => moment j0 v (recorded (target z.1) (rho z.1) (menu z.1))
      (Center.rest (rho z.1) (menu z.1) (cols z.1) (js z.1) (target z.1) z.2)) 0
  simp only [Fintype.sum_prod_type] at h
  refine h.symm.trans ?_
  apply sum_congr rfl
  intro t _
  rw [←mul_sum,←pairs]
  apply congrArg (fun u => m t * Center.total (C t) * u)
  simp_rw [avoidRate]
  rw [Center.centerSweep]
  apply sum_congr rfl
  intro D hD
  have h := mem_powerset.mp hD
  rw [margin v (rho t) j0 tot _ (need t) h,
    continued v (rho t) _ (need t) h,rateValue,←silentEq (rho t) (cols t) (js t) _ (need t) h,
    mul_left_comm]
  rfl

#print axioms rateEq
end Rim
end Seam
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
