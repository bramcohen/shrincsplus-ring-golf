import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
/-!
Counting form of the span-9 chain.  DRAFT, UNTESTED (not built).  No `sorry`.  Additive; imports two Mathlib modules only.
At span 9 (`N = 512`, `eps_a = 1`, `e2 = 0`, `k = 0`) the chain equation is `X - Y = 512 + w` with `X < 512 + 2 w`, `Y < 512`.
The solutions are `(X, Y) = (Y + 512 + w, Y)` with `Y < w` (since `X = Y + 512 + w < 512 + 2 w` iff `Y < w`): exactly `w` pairs, i.e. a fraction `w / (512 * (512 + 2 w))` of the `512 * (512 + 2 w)` pairs `(X, Y)`.
`chain_pairs_card` : `card = w` for `1 <= w <= 512`.
With `w = 2^(g-1)` this is the arithmetic source of rabatelr-1's rate of order `2^-g` times the path-bit factor.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset

theorem chain_pairs_card {w : ℕ} (hw1 : 1 ≤ w) (hw2 : w ≤ 512) :
    ((Finset.range (512 + 2 * w) ×ˢ Finset.range 512).filter
      (fun p : ℕ × ℕ => p.1 = p.2 + 512 + w)).card = w := by
  have : ((Finset.range (512 + 2 * w) ×ˢ Finset.range 512).filter
      (fun p : ℕ × ℕ => p.1 = p.2 + 512 + w)) = (Finset.range w).image (fun y => (y + 512 + w, y)) := by
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_image,
      Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hx, hy⟩, h⟩
      exact ⟨y, by omega, by omega, rfl⟩
    · rintro ⟨y', hy', hx', rfl⟩
      exact ⟨⟨by omega, by omega⟩, by omega⟩
  rw [this, Finset.card_image_of_injective _ (fun a b h => by simpa using congrArg Prod.snd h)]
  simp

#print axioms chain_pairs_card

end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
