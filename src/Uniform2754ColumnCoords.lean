import Uniform2754ColumnSiteWord

/-! UNTESTED. The level, index and count of a legal column site are read back from the low 40 bits of word 0 of its
query: index in bits 16 to 27, level minus one in bits 28 to 32, count in bits 33 to 39. -/
namespace Alias29.Shortage
open ShrincsGolf ShrincsGolfCandidate.S2795.Wire
open Alias29.Images
noncomputable section
namespace Site

/-- UNTESTED. Level, index and count from the low 40 bits of a column header word. -/
def coordsOf (W : ℕ) : ℕ × ℕ × ℕ := (W / 2 ^ 28 % 32 + 1, W / 65536 % 4096, W / 2 ^ 33 % 128)

/-- UNTESTED. Reading the low 40 bits of word 0 of a legal site gives back its level, index and count. -/
theorem coordsOf_word0 {x : Site} (h : x.ok) :
    coordsOf ((x.words 0).toNat % 2 ^ 40) = (x.k, x.i, x.n) := by
  rw [word0_low40 h]
  unfold Site.ok at h
  simp only [coordsOf, Prod.mk.injEq]
  exact ⟨by omega, by omega, by omega⟩

#print axioms coordsOf_word0
end Site
end
end Alias29.Shortage
