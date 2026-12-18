import Uniform2754OrdinaryHistoryProbeRimHistory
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

variable {m s : ℕ}
def insideFrame (w : Path) (s m : ℕ) (y : Site) :=
  ∃ j ≤ 2^(m-s),y=mark (w.site s) (m-s) j

theorem climb (w : Path) (p : t+1 ≤ m) (h : insideFrame w (t+1) m y) :
    insideFrame w t m y := by
  obtain ⟨k,b,e⟩ := h
  rw [w.follows,above] at e
  rw [insideFrame,show m-t=m-(t+1)+1 by omega]
  exact ⟨_,by rw [pow_succ];have q := smallOffset (m-(t+1)) (w.dir t);omega,e⟩

theorem ancestor (lo : s ≤ t) (hi : t ≤ m) (h : insideFrame w t m y) :
    insideFrame w s m y := by
  induction lo with
  | refl => exact h
  | step _ ih => exact ih (by omega) (climb w hi h)

theorem firstAlias (l : 36 ≤ m) (k : m ≤ 45) (f : frontier w (m-36) (a.site m))
    (hi : m ≤ t) (up : t ≤ 45) (g : a.site t=w.site t) :
    ∃ i,36 ≤ i ∧ i < t ∧ AliasSite (a.site i) (w.site i) := by
  have z : frontier w (m-36) (a.site (36+(m-36))) := by rw [Nat.add_sub_of_le l];exact f
  have ne := noCenter z (by omega)
  have v : 36 ≤ t := by omega
  clear hi f
  induction v with
  | refl => contradiction
  | @step i lo ih =>
    by_cases e : a.site i=w.site i
    · obtain ⟨j,p,q,r⟩ := ih (by omega) e
      exact ⟨j,p,by omega,r⟩
    rw [a.follows,w.follows] at g
    exact ⟨i,lo,by omega,aliasNeeded e g⟩

theorem atFront (h : AliasSite y x) : ∃ j ≤ 2^0,y=mark x 0 j := by
  rcases h with h|h
  · refine ⟨0,by decide,Fin.ext ?_⟩
    simp only [mark,pow_zero,mul_one,add_zero]
    unfold Geometry.same at h
    omega
  refine ⟨1,by decide,Fin.ext ?_⟩
  simp only [mark,pow_zero,mul_one]
  unfold Geometry.same at h
  omega
#print axioms firstAlias
end Rim
end Seam
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
