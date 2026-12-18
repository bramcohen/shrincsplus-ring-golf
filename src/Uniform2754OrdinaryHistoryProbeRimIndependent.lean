import Uniform2754OrdinaryHistoryProbeRimPairedMean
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


theorem independent (tot : ∑ i,v i=1) (r : ℚ)
    (m : T → ℚ) (target : T → Path) (rho : T → Ranks J)
    (menu : T → Finset Probe) (need : ∀ t,∀ q ∈ menu t,required q)
    (C : ∀ t,N → Center.Row p (target t)) (k : ℕ) :
    Signed.mix (List.replicate k (1-2048*r,2048*r))
      (fun i => ∑ z : T × (N → Draw J), ∑ b,
        (m z.1 * drawMass v z.2) * Center.total (C z.1) *
        moment j0 v (recorded (target z.1) (rho z.1) (menu z.1))
          (Center.rest (rho z.1) (menu z.1) (fun a => (z.2 a).1) (fun a => (z.2 a).2)
            (target z.1) b) i) 0 =
      ∑ t,m t * Center.total (C t) * paired (target t) (menu t)
        (meanRate v (rho t) r (target t) (Fintype.card N) k) := by
  rw [rateEq (N:=N) (T:=T × (N → Draw J)) v j0 tot r
    (fun z => m z.1 * drawMass v z.2) (fun z => target z.1) (fun z => rho z.1)
    (fun z a => (z.2 a).1) (fun z a => (z.2 a).2) (fun z => menu z.1)
    (fun z => need z.1) (fun z => C z.1) k,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro t _
  rw [←pairedMean (N:=N),mul_sum]
  apply sum_congr rfl
  intro d _
  ring
#print axioms independent
end Rim
end Seam
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
