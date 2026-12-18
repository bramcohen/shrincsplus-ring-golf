import Uniform2754OrdinaryHistoryProbeSignedRank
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

local instance : DecidableEq Probe := Classical.typeDecidableEq Probe

structure Account {X : Type} (p : X → Path) (w : Path) where
  pool : Finset X
  A : Bool → ℚ
  M : ℚ
  law : Law p w pool A
  mass : A false ≤ M

variable {X J : Type} [Fintype J] [DecidableEq J] {p : X → Path} {w : Path}
  (j0 : J) (v : J → ℚ)
abbrev Leaf (w : Path) (J : Type) := Report (entire w) × J

def Account.source (a : Account p w) : Leaf w J → ℚ :=
  Signed.tag none j0 v (frequency (entire w) p a.pool)
def Account.price (a : Account p w) : Leaf w J → ℚ :=
  Signed.tag none j0 v (table (entire w) 1033 a.M (a.A true))

def reserved : List (Account p w) → Prop
  | [] => True
  | a::L => (32+6*((L.length+1:ℕ):ℚ))*a.A true ≤ a.M ∧ reserved L

variable {hit : Report (entire w) → Finset Probe} {fire : Leaf w J → Finset Probe}
  (tot : ∑ j,v j=1) (low : ∀ j,0 ≤ v j)
  (ok : Fits w hit) (sub : ∀ x j,fire (x,j) ⊆ hit x)

include tot low
theorem Account.lift (a : Account p w) :
    Signed.Lift (none,j0) (a.source j0 v) (a.price j0 v) := by
  exact Signed.Lift.tagged none j0 v tot low
    (validLift a.law (by norm_num : (0:ℚ)<1033) (entireFront w) a.mass)

theorem lifts (L : List (Account p w)) :
    List.Forall₂ (Signed.Lift (none,j0)) (L.map (Account.source j0 v)) (L.map (Account.price j0 v)) := by
  induction L with
  | nil => exact List.Forall₂.nil
  | cons a L ih => exact List.Forall₂.cons (a.lift j0 v tot low) ih

include ok sub
theorem enough (L : List (Account p w)) (bound : reserved L) :
    Signed.Ready fire (none,j0) 1 (L.map (Account.price j0 v)) := by
  induction L with
  | nil => trivial
  | cons a L ih =>
    rw [List.map_cons,Signed.Ready,List.length_map]
    exact ⟨Signed.Good.tagged hit none j0 v tot low
      (signedOK ok (a.law.base.low true) bound.1) (scope ok).dark sub, ih bound.2⟩

theorem guardedPrice (L : List (Account p w)) (bound : reserved L)
    (special : Account p w) (S : Finset Probe) :
    Signed.eval fire ((special::L).map (Account.source j0 v)) S ≤
    Signed.eval fire ((special::L).map (Account.price j0 v)) S := by
  have dark : fire (none,j0) = ∅ :=
    subset_empty.mp ((sub none j0).trans (scope ok).dark.le)
  exact Signed.special fire (none,j0) dark (lifts j0 v tot low L)
    (enough j0 v tot low ok sub L bound) (special.lift j0 v tot low) S
#print axioms guardedPrice
end Seam
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
