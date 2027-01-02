import Uniform2752LargeFirstGrid
import Uniform2752LargeSweepCover

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
open Finset SweepMatrix
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
namespace Refresh

variable {X : Type} [Fintype X] [DecidableEq X]

/-- Invalid and omitted cells remain in the index type with zero weight. -/
def cellWeight (valid : X → Prop) (cells : X → Finset ℕ) (x : X) : ℚ :=
  if valid x then (cells x).card else 0

def cellMarkers (valid : X → Prop) (cells : X → Finset ℕ) (cut : ℕ) : Donor.Markers X where
  big := univ.filter fun x => valid x ∧ cut ≤ (cells x).card
  small := univ.filter fun x => ¬ (valid x ∧ cut ≤ (cells x).card)
  weight := cellWeight valid cells
  full := by simp

theorem cell_nonneg (valid : X → Prop) (cells : X → Finset ℕ) (cut : ℕ) (x : X) :
    0 ≤ (cellMarkers valid cells cut).weight x := by
  change 0 ≤ cellWeight valid cells x
  unfold cellWeight
  split <;> positivity

theorem cell_event (valid : X → Prop) (cells : X → Finset ℕ) (cut : ℕ)
    (T : Finset X) (ok : ∀ x ∈ T, valid x) (n : ℕ)
    (enough : n ≤ (T.biUnion cells).card) :
    let M := cellMarkers valid cells cut
    (M.big ∩ T).Nonempty ∨ (n : ℚ) ≤ ∑ x ∈ T ∩ M.small, M.weight x := by
  intro M
  by_cases hit : (M.big ∩ T).Nonempty
  · exact Or.inl hit
  right
  have sub : T ⊆ M.small :=
    fun x hx => M.full x fun e => hit ⟨x,mem_inter.mpr ⟨e,hx⟩⟩
  rw [inter_eq_left.mpr sub]
  have bound := enough.trans (card_biUnion_le)
  calc
    (n : ℚ) ≤ ∑ x ∈ T, ((cells x).card : ℚ) := by exact_mod_cast bound
    _ = _ := sum_congr rfl fun x hx => (if_pos (ok x hx) :
      cellWeight valid cells x = _).symm

end Refresh

namespace Refresh
open Contacts Donor Contacts.Sieve Contacts.Sieve.Columns.Fanout
variable {q : ℕ}

def retainedCell (s : ℕ) (k : Key) :=
  k.2.val ≤ 2^k.1.val ∧ ¬ Later.Grid.removed s k

def gridMarkers (s cut : ℕ) := cellMarkers (retainedCell s) Later.Grid.segment cut

theorem grid_cover {p : Tapes (Fin q)} {w : Path} {j s z u d : ℕ}
    (early : s < 36) (after : j < s) (need : request p w j s)
    (center : ∀ l, p.pos l s = w.site s → p.dir l s = w.dir s)
    (noD : ¬ occupied p s (siteD w s))
    (noO : ¬ occupied p (s+1) (siteO w s))
    (vz : Wave.valid q z) (book : Wave.Cyclic.Book q z u d)
    (n cut degree : ℕ) (pos : 0 < n) (cap : n ≤ (Wave.coverage q z u d).getD s 0) :
    ∃ T : Finset Key, (∀ k ∈ T, retainedCell s k ∧
        occupied p (s+2+k.1.val) (markerSite w s k.1.val k.2.val)) ∧
      1 ≤ ∑ A ∈ T.powerset, (gridMarkers s cut).coeff n degree A := by
  obtain ⟨T,enough,h⟩ := grid_request early after need center noD noO vz book
  have valid : ∀ k ∈ T, retainedCell s k := fun k hk => ⟨(h k hk).1,(h k hk).2.1⟩
  refine ⟨T,fun k hk => ⟨valid k hk,(h k hk).2.2⟩,?_⟩
  exact (gridMarkers s cut).cover n degree T (by positivity)
    (cell_nonneg (retainedCell s) Later.Grid.segment cut)
    (cell_event (retainedCell s) Later.Grid.segment cut T valid n (cap.trans enough))

end Refresh

#print axioms Refresh.cell_event
#print axioms Refresh.grid_cover
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
