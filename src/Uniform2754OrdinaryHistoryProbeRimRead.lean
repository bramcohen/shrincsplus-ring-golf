import Uniform2754OrdinaryHistoryProbeRimPlan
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

def readOut (w : Path) (B : Finset Probe) (V : Span) : ℕ → List Label → ℚ
  | t,[] => panel v ranks Seam.Tree.full w t V B
  | t,p::L =>
    pairBill v ranks Seam.Tree.full w t (unpack p) (tags B t (p::L)) +
      readOut w B V (t+1) L

theorem guardEq (w : Path) (need : ∀ q ∈ S,required q) (sub : R ⊆ S)
    (h : ∀ q ∈ R,∀ k,future k q) :
    panel v ranks S w t U R = panel v ranks Seam.Tree.full w t U R := by
  apply sum_congr rfl
  intro u _
  rw [billed,billed,monoUse v ranks need sub (fun q hq => h q hq (stamp u)),guardCanon h]

theorem compiled (w : Path) (need : ∀ q ∈ S,required q) (X : ℕ → Leaves)
    (B : Finset Probe) (base : ∀ q ∈ B,∀ k,future k q) (U : Span)
    (sub : pickups X B t n ⊆ S) :
    let d := compile w X t n U
    tally v ranks S w X B t n U = readOut v ranks w B d.last t d.program + d.count := by
  induction n generalizing t U with
  | zero =>
    simp only [tally,compile,readOut,Nat.cast_zero,add_zero]
    exact guardEq v ranks w need sub base
  | succ n ih =>
    have current := primaryEq (w:=w) (U:=U) v ranks need sub (recent X B t (n+1) base)
    have both := current.trans (primaryFlags v ranks w t U (X t) _)
    rw [allMasks X t (n+1) base,←tagEq w X B t (n+1) U] at both
    have tail : pickups X B (t+1) n ⊆ S := fun _ g =>
      sub (by rw [pickups];exact mem_union_right _ g)
    have h := ih (t:=t+1) (updateSpan U (w.dir t) (X t)) tail
    simp only [compile] at both h
    simp only [compile,tally,readOut,both,h,Nat.cast_add]
    ring
#print axioms compiled
end Rim
end Seam
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
