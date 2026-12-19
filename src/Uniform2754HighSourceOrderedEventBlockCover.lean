import Uniform2754HighSourceOrderedCoverSplit
import Uniform2754HighSourceOrderedEventDayCover
/-!
The block step by covers, on the real tapes (amine).  Built and axiom-checked (standard axioms only).  No `sorry`.  Additive.

`Event.valid k b x j` is `Valid (tapes k b) (path k x) (digits . b) (digits x) j` = `Joined (45 - j) (j + 1) (Sibling) or GoodSend`.  Reading it with `split_cover` at a boundary date `T` (`j + 1 <= T <= 46`):

  P(history H and valid j) <= P(history H and GoodSend j)
      + sum over block covers c (T - (j+1) levels) of
        P(history H and every cell of c is witnessed and every frontier node of c is Joined (46 - T) from T).

A `Sent` / `Visited` cell is witnessed by a helper: `cell_holds_iff`.  The frontier count `(front c).length` is the carried `m_d`.
The next block prices the frontier nodes; the in-block cells are priced by the cell rates (distinct cells of a cut have distinct date-site pairs; distinct helpers per cell is the leaf of the pricing step).
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section

/-- A cell is witnessed by a helper. -/
theorem cell_holds_iff (k : Fin 3) {q : ℕ} (b : Bucket q) (cell : Contacts.Cell) :
    cell.holds (Event.tapes k b) ↔
      match cell with
      | .vis t s => ∃ i, (Event.path k (b i)).site t = s
      | .sent t s => ∃ i, step ((Event.path k (b i)).site t) (!(Event.turn (b i) t)) = s := by
  cases cell <;> rfl

theorem day_block_union (k : Fin 3) (x : Ticket) {q : ℕ} (H : Fin q → Ticket → Prop) (j T : ℕ)
    (hj : j + 1 ≤ T) (hT : T ≤ 46) :
    probability (fun b : Bucket q => history H b ∧ Event.valid k b x j) ≤
      probability (fun b : Bucket q => history H b ∧
        GoodSend (Event.tapes k b) (Event.path k x) (Event.digits ∘ b) (Event.digits x) j) +
      ∑ c : BCover (T - (j + 1)), probability (fun b : Bucket q => history H b ∧
        (∀ cell ∈ BCover.cells (T - (j + 1)) c (j + 1) (Sibling (Event.path k x) j),
          cell.holds (Event.tapes k b)) ∧
        ∀ s ∈ BCover.front (T - (j + 1)) c (j + 1) (Sibling (Event.path k x) j),
          Joined (Event.tapes k b) (46 - T) T s) := by
  refine le_trans (prob_or_le _
    (fun b : Bucket q => history H b ∧
      GoodSend (Event.tapes k b) (Event.path k x) (Event.digits ∘ b) (Event.digits x) j)
    (fun b : Bucket q => history H b ∧
      Joined (Event.tapes k b) (45 - j) (j + 1) (Sibling (Event.path k x) j)) ?_)
    (add_le_add le_rfl ?_)
  · intro b hb
    have hv : Joined (Event.tapes k b) (45 - j) (j + 1) (Sibling (Event.path k x) j) ∨
        GoodSend (Event.tapes k b) (Event.path k x) (Event.digits ∘ b) (Event.digits x) j := hb.2
    rcases hv with h | h
    · exact Or.inr ⟨hb.1, h⟩
    · exact Or.inl ⟨hb.1, h⟩
  · refine prob_le_sum _ _ ?_
    intro b hb
    obtain ⟨c, hc1, hc2⟩ := split_cover (Event.tapes k b) hb.2 (k := T - (j + 1)) (by omega)
    refine ⟨c, hb.1, fun cell hcell => (hc1 cell hcell).1, fun s hs => ?_⟩
    have e1 : 45 - j - (T - (j + 1)) = 46 - T := by omega
    have e2 : j + 1 + (T - (j + 1)) = T := by omega
    have := hc2 s hs
    rwa [e1, e2] at this

#print axioms day_block_union
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
