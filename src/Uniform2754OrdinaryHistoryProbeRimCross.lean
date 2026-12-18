import Uniform2754OrdinaryHistoryProbeRimEdge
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

def visits (X : Leaves) (t : ℕ) (x : Site) (n : ℕ) (y : Site) :=
  ∃ ys ∈ Seam.Tree.paths X,trace ys t x (t+n)=y

theorem flank (X : Leaves) (t : ℕ) (x : Site) (r : Bool)
    (h : ∀ ys ∈ Seam.Tree.paths X,n < List.length ys) (k : n ≤ 9) :
    visits X t x n (mark x n (offset n r)) ↔ n < Seam.Tree.reach X r := by
  rw [Seam.Tree.reaches]
  constructor
  · rintro ⟨ys,hy,f⟩
    obtain ⟨z,rfl⟩ := (rimIff ys t x r (h ys hy) k).mp f
    exact ⟨z,hy⟩
  rintro ⟨z,hz⟩
  exact ⟨_,hz,(rimIff _ t x r (h _ hz) k).mpr ⟨z,rfl⟩⟩

theorem crossing (n : ℕ) (q : n+1 ≤ 9) (x : Site) (b : Bool) (i j : ℕ)
    (lo : i ≤ 2^n) (hi : j ≤ 2^n) :
    mark (step x b) n i=mark (step x (!b)) n j ↔ i=offset n (!b) ∧ j=offset n b := by
  rw [above,above]
  have g (r : Bool) (m : ℕ) (h : m ≤ 2^n) : offset n r+m ≤ 2^(n+1) := by
    cases r <;> simp [offset,pow_succ] <;> omega
  constructor
  · intro e
    have u := distinct q (g b _ lo) (g _ _ hi) e
    cases b <;> simp [offset] at u ⊢ <;> omega
  rintro ⟨rfl,rfl⟩
  rw [add_comm (offset n b)]
#print axioms flank
#print axioms crossing
end Rim
end Seam
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
