import Uniform2754OrdinaryHistoryProbeRimSpot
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

local instance rcFreeProbe : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {S R : Finset Probe} {U : Span} {X : Leaves}

variable {u : StampKey w}

variable {J : Type} [Fintype J] (v : J → ℚ) (ranks : Ranks J)
    {P Q : Finset Probe}

def side (w : Path) (lo : 36 ≤ t) (hi : t ≤ 44) (b : Bool) :=
  spot (n:=0) w lo (by omega) (if b then 1 else 0)

theorem sideStamp (w : Path) (lo : 36 ≤ t) (hi : t ≤ 44) (b : Bool) :
    stamp (side w lo hi b)=t := by unfold side;simp only [spotTime,Nat.add_zero]

theorem sidePt (w : Path) (lo : 36 ≤ t) (hi : t ≤ 44) (b : Bool) :
    pt (side w lo hi b)=incoming (w.site t) b := by
  unfold side
  rw [spotSite]
  apply Fin.ext
  cases b <;> simp [mark,incoming] <;> omega

theorem sideWhich (w : Path) (lo : 36 ≤ t) (hi : t ≤ 44) (b : Bool) :
    which (side w lo hi b)=b := by
  rw [which,sideStamp,sidePt]
  cases b
  · apply decide_eq_false
    intro e
    have p := congrArg Fin.val e
    simp [incoming] at p
    omega
  exact decide_eq_true rfl

theorem sideBill (w : Path) (lo : 36 ≤ t) (hi : t ≤ 44) (b : Bool) (U : Span) (Q : Finset Probe) :
    localBill v ranks w t U Q (side w lo hi b) =
      if U b=0 then localFee v ranks (side w lo hi b) Q else 1 := by
  rw [localBill,sideStamp,Nat.sub_self]
  have h : flagged U (w.site t) 0 (pt (side w lo hi b)) ↔ ¬ U b=0 := by
    unfold side
    rw [spotSite,flaggedAt U _ (by decide) (Nat.le_of_lt_succ (Fin.isLt _))]
    cases b <;> simp [Bool.exists_bool,offset] <;> omega
  simp only [h,ite_not]

theorem two (w : Path) (lo : 36 ≤ t) (hi : t ≤ 44) (U : Span) (Q : Finset Probe) :
    (∑ u ∈ primaryAt w t,localBill v ranks w t U Q u) =
      ∑ b : Bool,if U b=0 then localFee v ranks (side w lo hi b) Q else 1 := by
  have p := sumLayer (n:=0) w lo (by omega) (localBill v ranks w t U Q)
  refine p.trans ?_
  change (∑ i : Fin 2,localBill v ranks w t U Q (spot (n:=0) w lo (by omega) i)) = _
  rw [Fin.sum_univ_two,Fintype.sum_bool,add_comm]
  exact congrArg₂ (·+·) (sideBill v ranks w lo hi true U Q) (sideBill v ranks w lo hi false U Q)
#print axioms two
end Rim
end Seam
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
