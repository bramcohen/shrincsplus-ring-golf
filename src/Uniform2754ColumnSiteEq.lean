import Uniform2754ColumnSiteWord

/-! UNTESTED. Two legal column sites have equal masked headers (low 40 bits of word 0) exactly when they have the
same level, index and count, whatever their child nodes are. -/
namespace Alias29.Shortage
open ShrincsGolf ShrincsGolfCandidate.S2795.Wire
open Alias29.Images
noncomputable section
namespace Site

/-- UNTESTED. Equal masked headers iff equal coordinates, for legal sites. -/
theorem word0_low40_iff {x y : Site} (hx : x.ok) (hy : y.ok) :
    (x.words 0).toNat % 2 ^ 40 = (y.words 0).toNat % 2 ^ 40 ↔ (x.k = y.k ∧ x.i = y.i ∧ x.n = y.n) := by
  rw [word0_low40 hx, word0_low40 hy]
  unfold Site.ok at hx hy
  constructor
  · intro e
    omega
  · rintro ⟨a, b, c⟩
    rw [a, b, c]

#print axioms word0_low40_iff
end Site
end
end Alias29.Shortage
