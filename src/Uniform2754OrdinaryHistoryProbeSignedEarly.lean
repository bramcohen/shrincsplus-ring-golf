import Uniform2754OrdinaryHistoryProbeSignedAgree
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

variable {a w : Path} {n t : ℕ}

theorem frontBefore (front : frontier w n (a.site (36+n))) (k : n ≤ 9)
    (lo : 36≤t) (up : t≤44) (al : AliasSite (a.site t) (w.site t)) :
    36+n=t := by
  have g : frontier w (t-36) (a.site (36+(t-36))) :=
    ⟨_,tapeReach w.site w.dir w.follows 36 (t-36),by rw [Nat.add_sub_of_le lo];exact al⟩
  have u := unique front g k (by omega)
  omega
theorem centerBefore (front : frontier w n (a.site (36+n))) (k : n ≤ 9)
    (lo : 36≤t) (up : t≤44) (e : a.site t=w.site t) :
    36+n ≤ t := by
  have start := noCenter front k
  induction t with
  | zero => omega
  | succ t ih =>
    have l : 36≤t := by
      by_contra! h
      exact start (by rw [show 36=t+1 by omega];exact e)
    by_cases h : a.site t=w.site t
    · exact (ih l (by omega) h).trans (by omega)
    rw [a.follows,w.follows] at e
    have u := frontBefore front k l (by omega) (aliasNeeded h e)
    omega

theorem directBefore (front : frontier w n (a.site (36+n))) (k : n ≤ 9)
    (lo : 36≤t) (up : t≤44) {u v : ℕ → ℕ}
    (e : Direct (unitTape a) w (fun _ => u) v t) : 36+n ≤ t := by
  by_cases h : a.site t=w.site t
  · exact centerBefore front k lo up h
  apply le_of_eq
  apply frontBefore front k lo up
  rcases e with ⟨_,f⟩|⟨_,f,_⟩
  · change a.site (t+1)=Sibling w t at f
    rw [a.follows] at f
    exact aliasNeeded h f
  exact aliasNeeded h f
#print axioms directBefore
end Seam
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
