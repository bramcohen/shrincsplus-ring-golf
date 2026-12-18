import Uniform2754OrdinaryHistoryProbeRimFlags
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

def updateSpan (U : Span) (b : Bool) (X : Leaves) : Span :=
  fun r => if r=b then U b-1 else Seam.Tree.reach X b

def lost (U : Span) (b : Bool) (X : Leaves) :=
  max (U (!b) - 1) (Seam.Tree.reach X (!b))

theorem flaggedAt (U : Span) (x : Site) (k : n ≤ 9) (m : j ≤ 2^n) :
    flagged U x n (mark x n j) ↔ ∃ b,n < U b ∧ j=offset n b := by
  constructor
  · rintro ⟨b,u,g⟩
    exact ⟨b,u,distinct k m (smallOffset _ _) g⟩
  rintro ⟨b,u,rfl⟩
  exact ⟨b,u,rfl⟩

theorem keepStep (U : Span) (X : Leaves) (x : Site) (b : Bool)
    (h : n+1 ≤ 9) (k : j ≤ 2^n) (len : ∀ ys ∈ Seam.Tree.paths X,n < List.length ys) :
    (flagged U x (n+1) (mark (step x b) n j) ∨
      visits X t (step x (!b)) n (mark (step x b) n j)) ↔
      flagged (updateSpan U b X) (step x b) n (mark (step x b) n j) := by
  rw [inherits U x b h k,joins X t x b h k len,flaggedAt _ _ (by omega) k]
  cases b <;> simp [updateSpan,Bool.exists_bool] <;> tauto

theorem loseStep (U : Span) (X : Leaves) (x : Site) (b : Bool)
    (h : n+1 ≤ 9) (len : ∀ ys ∈ Seam.Tree.paths X,n < List.length ys) :
    let y := mark (step x (!b)) n (offset n (!b))
    (flagged U x (n+1) y ∨ visits X t (step x (!b)) n y) ↔ n < lost U b X := by
  dsimp only
  rw [inherits U x (!b) h (smallOffset _ _),flank X t _ (!b) len (by omega),lost,lt_max_iff]
  simp

theorem lostBound (U : Span) (X : Leaves) (b : Bool)
    (k : U (!b) ≤ n+1) (len : ∀ ys ∈ Seam.Tree.paths X,List.length ys=n) :
    lost U b X ≤ n := by
  apply max_le (by omega)
  by_contra! q
  obtain ⟨z,g⟩ := (Seam.Tree.reaches X (!b) n).mp q
  have t := len _ g
  rw [List.length_append,List.length_replicate] at t
  omega
#print axioms keepStep
#print axioms loseStep
end Rim
end Seam
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
