import Uniform2754HighSourceOrderedEventClosure
import Uniform2754HighSourceOrderedEventWideZero
/-!
The class closure leaf with the resolved-`b` branch (amine).  Built and axiom-checked (standard axioms only).  No `sorry`.  Additive.

`ClosureLeaf3` extends `ClosureLeaf` by the third type of the leader's ruling (18 Dec): a helper whose end status is `b` but which resolved a day of block `t0` (alias hit): resolving day `t` means it
Visited the sibling at `t + 1` (offset `+-1`, the Visited pin at depth 0, `ref = t`) or was Sent to the sibling from the alias parent (the Sent pin, `ref = t - 1`), so the same `Inert` with
`t0 - 1 <= ref <= t0 + 3` applies.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
noncomputable section

variable (k : Fin 3) (x : Ticket) (PS : Fin 4 → ℕ → Finset Site)

/-- The leaf for the three types: departed `x`, pinned `p l`, and `b` with a resolved bit in block `t0`. -/
def ClosureLeaf3 (t0 : ℕ) (y : Ticket) : Prop :=
  (stB k x t0 PS y 4 = St.x ∨ (∃ l, stB k x t0 PS y 4 = St.p l) ∨
      (stB k x t0 PS y 4 = St.b ∧ ∃ d, d < 4 ∧ resolves k x y (t0 + d))) →
    ∃ ref, t0 ≤ ref + 1 ∧ ref ≤ t0 + 3 ∧ Inert k x PS y ref

theorem ClosureLeaf3.toLeaf {t0 : ℕ} {y : Ticket} (h : ClosureLeaf3 k x PS t0 y) :
    ClosureLeaf k x PS t0 y := fun hs => by
  refine h ?_
  rcases hs with hs | ⟨l, hs⟩
  · exact Or.inl hs
  · exact Or.inr (Or.inl ⟨l, hs⟩)

/-- For the resolved `b` type the closure gives the next block's inertness. -/
theorem closure3_block {t0 : ℕ} {y : Ticket} (h : ClosureLeaf3 k x PS t0 y)
    (hb : stB k x t0 PS y 4 = St.b) (d0 : ℕ) (hd0 : d0 < 4) (hr : resolves k x y (t0 + d0))
    (d : ℕ) (hd : d < 4) :
    ¬ resolves k x y (t0 + 4 + d) ∧ ¬ onS k x y (t0 + 4 + (d + 1)) ∧
      pinAt k PS y (t0 + 4 + (d + 1)) = none := by
  obtain ⟨ref, h1, h2, hI⟩ := h (Or.inr (Or.inr ⟨hb, d0, hd0, hr⟩))
  exact inert_block k x PS h1 h2 hI d hd

#print axioms closure3_block
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
