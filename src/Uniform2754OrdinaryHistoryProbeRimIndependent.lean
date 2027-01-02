import Uniform2754OrdinaryHistoryProbeRimAverage
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

section
section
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
end Rim
end Seam
end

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

theorem pairedMean (r : ℚ) (w : Path) (k : ℕ) (S : Finset Probe) :
    (∑ d : N → Draw J, drawMass v d * paired w S
      (rateValue v ranks (fun i => (d i).1) (fun i => (d i).2) r w k)) =
    paired w S (meanRate v ranks r w (Fintype.card N) k) := by
  simp_rw [←pairs,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro D _
  rw [←expected (N:=N),mul_sum]
  apply sum_congr rfl
  intro d _
  rw [mul_left_comm]
end Rim
end Seam
end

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
end Rim
end Seam
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
