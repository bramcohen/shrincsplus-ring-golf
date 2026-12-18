import Uniform2754OrdinaryHistoryProbeSignedEarly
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

theorem incomingPair (x : Site) (b : Bool) : Pair (incoming x b) (step x b) := by
  have e : step (incoming x b) (!b) = step x b := by
    apply Fin.ext
    cases b <;> simp [step,incoming] <;> omega
  exact e ▸ pairStep _ _

theorem childOf {a : Path} {t i : ℕ} {x : Site} (ys : List Bool)
    (lo : t ≤ i) (hi : i < t+ys.length) (e : a.site i=trace ys t x i) :
    branchHit (unitTape a) () ys t x := by
  induction ys generalizing t x with
  | nil => simp at hi;omega
  | cons b ys ih =>
    rw [List.length_cons] at hi
    rw [branchHit]
    by_cases k : t=i
    · subst i
      left
      change Pair (a.site t) _
      rw [e,trace,if_pos rfl]
      exact incomingPair x b
    rw [trace,if_neg k] at e
    right
    exact ih (by omega) (by omega) e

theorem serveHit {a w : Path} {n t : ℕ} {u v : ℕ → ℕ} {ys : List Bool}
    (f : frontier w n (a.site (36+n))) (k : n ≤ 9)
    (lo : 36≤t) (hi : t<44) (len : ys.length=45-t)
    (m : branchHit (unitTape a) () ys (t+1) (Sibling w t)) :
    Direct (unitTape a) w (fun _ => u) v t ∨
      (t < 36+n ∧ a.site (36+n)=trace ys (t+1) (Sibling w t) (36+n)) := by
  by_cases h : a.site (t+1)=Sibling w t
  · exact Or.inl (Or.inl ⟨(),h⟩)
  have z := tapeReach w.site w.dir w.follows 36 (t-36)
  rw [Nat.add_sub_of_le lo] at z
  obtain ⟨i,l,g,r,e⟩ := branchTrigger ys (by omega) (branchStep lo z) h m
  have v' : frontier w (i-36) (a.site (36+(i-36))) := by rw [show 36+(i-36)=i by omega];exact r
  have b := unique f v' k (by omega)
  right
  rw [show 36+n=i by omega]
  exact ⟨by omega,e⟩
#print axioms serveHit
end Seam
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
