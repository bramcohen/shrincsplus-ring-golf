import Uniform2754OrderedSoundSkeleton
import Uniform2754OrderedDominance
/-!
UNTESTED (not built by the author).

Piece (19): `OrderedSound` from one dominating placement term per cell.  Glue of
`OrderedSoundSkeleton.orderedSound_of_bound` with `OrderedAssign.le_shapesSum_of_term`.

The price is the assembled `shapesSum` over families indexed by the cell data `(k, j, m)` and the load `n`:
shapes `Sh k j m n`, suffix cells `S k j m n s`, tables `T`, prefix prices `Pf`, numbers `kk`, `mm`.

`orderedSound_of_term` needs only: the menu check, nonnegativity of the data, and for every unprojected cell a
witness (shape `s`, suffix cell `x`, marks `i j h` inside their bounds) whose placement term dominates
`cellWeight * physCost`.

Consumer: closing `OrderedSound proj O` for `PriceBridge.endpointPriced_of_table`, once the shape, table and
prefix-price data exist; for a full proof the witness is the generator's dominating term.  Nothing else uses it.

No `sorry`.
-/
namespace Uniform2754.OrderedSoundSkeleton
open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open Uniform2754.OrderedMenu Uniform2754.OrderedLoad Uniform2754.OrderedPrice Uniform2754.OrderedAssign

theorem orderedSound_of_term {σ : Type*} (proj : Fin 3 → ℕ → ℕ → Fin 9 → Prop)
    (Sh : Fin 3 → ℕ → ℕ → ℕ → Finset σ) (S : Fin 3 → ℕ → ℕ → ℕ → σ → Finset (ℕ × ℕ × ℕ × ℕ))
    (T : Fin 3 → ℕ → ℕ → ℕ → σ → ℕ → ℕ → ℕ → ℕ → ℚ) (Pf : Fin 3 → ℕ → ℕ → ℕ → σ → ℕ → ℚ)
    (kk mm : Fin 3 → ℕ → ℕ → ℕ → σ → ℕ)
    (hT : ∀ k j m n s A B C D, 0 ≤ T k j m n s A B C D) (hP : ∀ k j m n s f, 0 ≤ Pf k j m n s f)
    (menu : ∀ (k : Fin 3) e j (m : Fin 9), Link.Cell k e j m → ¬ proj k (e+1) j m →
      orderedMenu (j + 1) (m.val + 3) (e + 1))
    (witness : ∀ (k : Fin 3) e j (m : Fin 9), Link.Cell k e j m → ¬ proj k (e+1) j m →
      ∃ s ∈ Sh k j m.val (if j + 1 ≤ 32 then indexLoad (e + 1) else e + 1),
      ∃ x ∈ S k j m.val (if j + 1 ≤ 32 then indexLoad (e + 1) else e + 1) s,
      ∃ i jj h : ℕ, i ≤ x.2.1 ∧ jj ≤ x.2.2.1 ∧ h ≤ x.2.2.2 ∧
        Link.cellWeight k e j * Link.physCost k (e+1) j m ≤
          T k j m.val (if j + 1 ≤ 32 then indexLoad (e + 1) else e + 1) s x.1 x.2.1 x.2.2.1 x.2.2.2 *
            assignFee (Pf k j m.val (if j + 1 ≤ 32 then indexLoad (e + 1) else e + 1) s
              (assignCount x.1 x.2.1 x.2.2.1 i jj)) x.2.1 x.2.2.1 x.2.2.2 i jj h
              (freeSlots (if j + 1 ≤ 32 then indexLoad (e + 1) else e + 1) (kk k j m.val
                (if j + 1 ≤ 32 then indexLoad (e + 1) else e + 1) s) (mm k j m.val
                (if j + 1 ≤ 32 then indexLoad (e + 1) else e + 1) s) (assignCount x.1 x.2.1 x.2.2.1 i jj))) :
    Link.OrderedSound proj (orderedO fun k j m q =>
      shapesSum (Sh k j m q) (S k j m q) (T k j m q) (Pf k j m q) q (kk k j m q) (mm k j m q)) := by
  apply orderedSound_of_bound proj _ menu
  intro k e j m hc hp
  obtain ⟨s, hs, x, hx, i, jj, h, hi, hj, hh, hX⟩ := witness k e j m hc hp
  set N : ℕ := (if j + 1 ≤ 32 then indexLoad (e + 1) else e + 1) with hN
  have hT' : ∀ t A B C D, 0 ≤ T k j m.val N t A B C D := fun t A B C D => hT k j m.val N t A B C D
  have hP' : ∀ t f, 0 ≤ Pf k j m.val N t f := fun t f => hP k j m.val N t f
  exact le_shapesSum_of_term (Sh := Sh k j m.val N) (S := S k j m.val N) (T := T k j m.val N)
    (Pf := Pf k j m.val N) hT' hP' N (kk k j m.val N) (mm k j m.val N) hs hx hi hj hh hX

#print axioms orderedSound_of_term

end Uniform2754.OrderedSoundSkeleton
