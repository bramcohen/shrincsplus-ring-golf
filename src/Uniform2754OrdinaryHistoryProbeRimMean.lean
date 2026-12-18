import Uniform2754OrdinaryHistoryProbeRimAverage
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



variable [DecidableEq N]
abbrev Draw (J : Type) := PhysicalRanks.Column × J

def hush (w : Path) (e : Key) (d : Draw J) : ℚ :=
  ((Center.silentWords ranks Seam.Tree.full (fun _ : Unit => d.1)
    (fun _ => d.2) w (tags e.2 36 e.1.program) ()).card : ℚ)

def mean (w : Path) (e : Key) :=
  ∑ d : Draw J,(v d.2/1020)*hush ranks w e d

def drawMass (d : N → Draw J) := ∏ i,v (d i).2/1020

def meanRate (r : ℚ) (w : Path) (n k : ℕ) (e : Key) :=
  mean v ranks w e ^ n * (1-12*r+r*continuation v ranks w e)^k

theorem expected (r : ℚ) (w : Path) (k : ℕ) (e : Key) :
    (∑ d : N → Draw J, drawMass v d *
      rateValue v ranks (fun i => (d i).1) (fun i => (d i).2) r w k e) =
      meanRate v ranks r w (Fintype.card N) k e := by
  have h := Fintype.prod_sum (fun (_ : N) (x : Draw J) => (v x.2/1020)*hush ranks w e x)
  rw [prod_const,card_univ] at h
  rw [meanRate,mean,h,sum_mul]
  apply sum_congr rfl
  intro d _
  rw [prod_mul_distrib,rateValue,←mul_assoc]
  rfl
#print axioms expected
end Rim
end Seam
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
