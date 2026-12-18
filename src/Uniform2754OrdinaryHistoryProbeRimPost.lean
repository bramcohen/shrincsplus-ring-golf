import Uniform2754OrdinaryHistoryProbeRimNine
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

local instance rcFrontProbe : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {S R : Finset Probe} {U : Span} {X : Leaves}

variable {u : StampKey w}

variable {J : Type} [Fintype J] (v : J → ℚ) (ranks : Ranks J)
    {P Q : Finset Probe}

variable {b d : Bool} {s : ℕ}
theorem afterFront (f : frontier w n (a.site (36+n))) (lo : 36+n < t) (hi : t ≤ 45)
    (h : Geometry.reaches (w.site 36).val (t-36) x.val)
    (e : Pair (a.site t) (step x b)) : a.site t=x := by
  by_contra ne
  have y : frontier w (t-36) (a.site (36+(t-36))) := by
    rw [Nat.add_sub_of_le (show 36 ≤ t by omega)]
    exact ⟨_,h,(alternate ne e).2⟩
  have := unique f y (by omega) (by omega)
  omega

theorem postChild (f : frontier w n (a.site (36+n))) (lo : 36+n < t) (hi : t ≤ 45)
    (e : step (a.site t) b=step (w.site t) d) : a.site t=w.site t ∧ b=d := by
  have u := tapeReach w.site w.dir w.follows 36 (t-36)
  rw [Nat.add_sub_of_le (show 36 ≤ t by omega)] at u
  have z := afterFront f lo hi u (b:=d) (e ▸ pairStep _ _)
  rw [z] at e
  exact ⟨z,stepChoice e⟩

theorem postSite (f : frontier w n (a.site (36+n))) (lo : 36+n+1 ≤ t) (hi : t ≤ 46) :
    a.site t=w.site t ↔ a.site (36+n+1)=w.site (36+n+1) ∧
      ∀ i,36+n < i → i < t → a.dir i=w.dir i := by
  induction lo with
  | refl => exact ⟨fun p => ⟨p,fun i u k => False.elim (by omega)⟩,fun h => h.1⟩
  | @step t ht ih =>
    rw [Path.follows,Path.follows]
    constructor
    · intro e
      obtain ⟨p,q⟩ := postChild f ht (by omega) e
      obtain ⟨g,u⟩ := (ih (by omega)).mp p
      refine ⟨g,fun i j h => ?_⟩
      by_cases m : i=t
      · exact m ▸ q
      exact u i j (by omega)
    rintro ⟨g,e⟩
    rw [e t ht (by omega),(ih (by omega)).mpr ⟨g,fun i u k => e i u (by omega)⟩]
#print axioms postSite
end Rim
end Seam
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
