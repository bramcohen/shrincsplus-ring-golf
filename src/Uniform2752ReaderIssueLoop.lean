import HonestRetryTape

/-! ReaderIssueBuckets2752 §4. A finite return from a cursor whose
physical offer budget can exceed the remaining reference offers.
The refusal counter is checked before any request to resume. -/
namespace Uniform2752.Reuse.Mask.LogRows
open Alias29.SignRetry
set_option autoImplicit false

abbrev Replies (n : ℕ) := Fin n → BitVec 256

/-- Local saved-frame obligations. The advance relation may include a
finite sequence of machine instructions. A resume is needed only when
both reference counters are still positive. -/
structure Cursor (S : Type) (visit : Visit Unit (BitVec 256)) where
  ready : ∀ {n}, Replies n → ℕ → ℕ → S → Prop
  advance : S → S → Prop
  one : S → Prop
  accept : ∀ {n k budget pad s} {t : Replies (n+1)}, ready t budget pad s →
    n+1 ≤ budget → pad + (k+1) = 14 → visit n k () (t 0) = .issue →
    ∃ u, advance s u ∧ one u
  resume : ∀ {n k budget pad s} {t : Replies (n+1)} (b : ℕ), ready t budget pad s →
    n+1 ≤ budget → pad + (k+1) = 14 → 0 < n → pad+b < 14 →
    ((b = 0 ∧ visit n k () (t 0) = .skip ()) ∨
     (b = 1 ∧ visit n k () (t 0) = .retry ())) →
    ∃ u, advance s u ∧ ready (fun i : Fin n => t i.succ) (budget-1) (pad+b) u

namespace Cursor
variable {S : Type} {visit : Visit Unit (BitVec 256)} (c : Cursor S visit)

inductive Returns : S → Prop where
  | last {s u} : c.advance s u → c.one u → Returns s
  | more {s u} : c.advance s u → Returns u → Returns s

theorem positive {n k : ℕ} {t : Replies n} (ok : exhausted visit n k () t = false) :
    0 < n ∧ 0 < k := by
  cases n <;> cases k <;> simp_all [exhausted]

theorem run {n k budget pad : ℕ} {s : S} {t : Replies n}
    (r : c.ready t budget pad s) (offers : n ≤ budget) (slots : pad + k = 14)
    (ok : exhausted visit n k () t = false) : c.Returns s := by
  induction n generalizing k budget pad s with
  | zero => simp [exhausted] at ok
  | succ n ih =>
    cases k with
    | zero => simp [exhausted] at ok
    | succ k =>
      rw [exhausted] at ok
      cases h : visit n k () (t 0) with
      | issue =>
        obtain ⟨u,a,o⟩ := c.accept r offers slots h
        exact .last a o
      | skip v =>
        cases v
        rw [h] at ok
        have pos := positive ok
        obtain ⟨u,a,ru⟩ := c.resume 0 r offers slots pos.1 (by omega) (.inl ⟨rfl,h⟩)
        exact .more a (ih ru (by omega) (by omega) ok)
      | retry v =>
        cases v
        rw [h] at ok
        have pos := positive ok
        obtain ⟨u,a,ru⟩ := c.resume 1 r offers slots pos.1 (by omega) (.inr ⟨rfl,h⟩)
        exact .more a (ih ru (by omega) (by omega) ok)

end Cursor
end Uniform2752.Reuse.Mask.LogRows
