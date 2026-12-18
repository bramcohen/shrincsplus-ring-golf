import Uniform2754OrdinaryHistoryProbeRimTally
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

def Ready (S : Finset Probe) (X : ℕ → Leaves) :=
  ∀ t,36 ≤ t → t<44 → X t ∈ Seam.Tree.all (45-t) ∧
     Seam.Tree.family t (Seam.Tree.paths (X t)) ⊆ S

theorem pass (tot : ∑ j,v j=1) (lo : 36 ≤ t) (hi : t+n ≤ 44)
    (h : reached R w t U) (old : past S R t)
    (bound : ∀ b,U b ≤ 46-t)
    (X : ℕ → Leaves) (live : Ready S X) (B : Finset Probe)
    (base : ∀ q ∈ B,∀ k,future k q) :
    panel v ranks S w t U (pickups X B t n) = tally v ranks S w X B t n U := by
  induction n generalizing t U R with
  | zero => rw [pickups,tally]
  | succ n ih =>
    obtain ⟨hx,ok⟩ := live t lo (by omega)
    have follow := ih (t:=t+1) (by omega) (by omega) (carry lo h hx)
      (pastAdd old lo (by omega) hx ok) (rangeNext (by omega) bound hx _)
    rw [tally,pickups,update v ranks tot lo (by omega) h old bound hx ok
      (recent X B _ _ base),follow]

variable [DecidableEq J] (j0 : J)
theorem total (tot : ∑ j,v j=1) (w : Path)
    (X : ℕ → Leaves) (live : Ready S X) (B : Finset Probe)
    (base : ∀ q ∈ B,∀ k,future k q) :
    Center.margin j0 v S w ranks (pickups X B 36 8) =
      12 - tally v ranks S w X B 36 8 (fun _ => 0) := by
  have h : past S ∅ 36 := by simp [past]
  rw [←pass (n:=8) v ranks tot (by decide : 36 ≤ 36) (by decide) (beginAt w) h
    (fun _ => by decide) X live B base,panelEq v ranks tot (beginAt w) h,initial,
    empty_union,Center.marginEq j0 v S tot]
#print axioms total
end Rim
end Seam
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
