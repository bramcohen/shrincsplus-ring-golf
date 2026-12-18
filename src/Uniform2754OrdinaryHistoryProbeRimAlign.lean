import Uniform2754OrdinaryHistoryProbeRimIndependent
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

local instance rcmatchProbe : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {S R : Finset Probe} {U : Span} {X : Leaves}

variable {u : StampKey w}



variable {b d : Bool}

theorem together (start : a.site 36=w.site 36) (lo : 36≤t) (hi : t≤45)
    (h : Geometry.reaches (w.site 36).val (t-36) x.val)
    (e : Pair (a.site t) (step x b)) : a.site t=x := by
  by_contra ne
  have f : frontier w (t-36) (a.site (36+(t-36))) := by
    rw [Nat.add_sub_of_le lo]
    exact ⟨_,h,(alternate ne e).2⟩
  exact noCenter f (by omega) start

theorem childTogether (start : a.site 36=w.site 36) (lo : 36≤t) (hi : t≤45)
    (e : step (a.site t) b=step (w.site t) d) : a.site t=w.site t ∧ b=d := by
  have u := tapeReach w.site w.dir w.follows 36 (t-36)
  rw [Nat.add_sub_of_le lo] at u
  have z := together start lo hi u (b:=d) (e ▸ pairStep _ _)
  rw [z] at e
  exact ⟨z,stepChoice e⟩

theorem aligned (start : a.site 36=w.site 36) (lo : 36≤t) (hi : t≤46) :
    a.site t=w.site t ↔ ∀ i,36 ≤ i → i < t → a.dir i=w.dir i := by
  induction lo with
  | refl =>
    exact ⟨fun _ i g h => False.elim (by omega), fun _ => start⟩
  | @step t ht ih =>
    rw [Path.follows,Path.follows]
    constructor
    · intro e i g h
      obtain ⟨p,q⟩ := childTogether start ht (by omega) e
      by_cases m : i=t
      · exact m ▸ q
      exact (ih (by omega)).mp p i g (by omega)
    intro e
    rw [e t ht (by omega),(ih (by omega)).mpr (fun i g h => e i g (by omega))]
#print axioms aligned
end Rim
end Seam
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
