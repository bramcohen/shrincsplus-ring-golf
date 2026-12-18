import Uniform2754OrdinaryHistoryProbeRimUpdateFee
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

def pickups (X : ℕ → Leaves) (B : Finset Probe) (t : ℕ) : ℕ → Finset Probe
  | 0 => B
  | h+1 => Seam.Tree.family t (Seam.Tree.paths (X t)) ∪ pickups X B (t+1) h

theorem recent (X : ℕ → Leaves) (B : Finset Probe) (t n : ℕ)
    (base : ∀ q ∈ B,∀ k,future k q) :
    ∀ q ∈ pickups X B t n,future t q := by
  induction n generalizing t with
  | zero => exact fun q h => base q h t
  | succ n ih =>
    intro q h
    rw [pickups] at h
    rcases mem_union.mp h with a|a
    · obtain ⟨_,_,rfl⟩ := mem_image.mp a
      exact le_rfl
    have k := ih (t+1) q a
    cases q <;> simp only [future] at k ⊢ <;> first | trivial | omega

theorem rangeNext (hi : t<44) (bound : ∀ b,U b ≤ 46-t) (hx : X ∈ Seam.Tree.all (45-t))
    (r b : Bool) : updateSpan U r X b ≤ 46-(t+1) := by
  rw [updateSpan]
  split
  · have := bound r
    omega
  by_contra! h
  obtain ⟨v,hv⟩ := (Seam.Tree.reaches _ _ _).mp h
  have q := (memWords _ _).mp (Seam.Tree.selected hx hv)
  rw [List.length_append,List.length_replicate] at q
  omega

def tally (S : Finset Probe) (w : Path) (X : ℕ → Leaves) (B : Finset Probe) :
    ℕ → ℕ → Span → ℚ
  | t,0,U => panel v ranks S w t U B
  | t,n+1,U =>
    pairBill v ranks S w t U (pickups X B t (n+1)) +
      (tally S w X B (t+1) n (updateSpan U (w.dir t) (X t)) +
       ((blocked (X t):ℚ)+lost U (w.dir t) (X t)))

#print axioms rangeNext
end Rim
end Seam
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
