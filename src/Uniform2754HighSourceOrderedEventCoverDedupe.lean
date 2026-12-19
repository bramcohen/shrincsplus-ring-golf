import Uniform2754HighSourceOrderedEventCoverRoots
/-!
The cover step with the DEDUPED price (amine).  Built and axiom-checked (standard axioms only).  No `sorry`.  Additive.

A cover family may use the same `(date, site)` cell twice (two roots, or a deep cover); one helper then witnesses both.  The price therefore counts each DISTINCT cell once:
`cellSet L` is the `Finset` of distinct cells of the cell lists `L d`.  No distinctness assumption is needed.

* `dedupe_cells_union` : witnessing all cells of a `Finset S` of cells, with the next level carried (`witness_union_rest` over `K = ↥S`).  The leaf `hleaf` is the per-helper bound for ANY finite set of cells (sets have pairwise distinct cells by construction).
* `cover_step_dedupe` : `BoxIH Cls (roots Joined and Rx) (sum over cover families c of (prod over distinct cells (q r)) * Vn c)`, where `Vn c` is the next level's price of the frontier and `Rx`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section

local instance cellDecEq : DecidableEq Contacts.Cell := Classical.decEq _

/-- The distinct cells of the cell lists. -/
def cellSet {D : Type} [Fintype D] (L : D → List Contacts.Cell) : Finset Contacts.Cell :=
  Finset.univ.biUnion fun d => (L d).toFinset

theorem mem_cellSet {D : Type} [Fintype D] (L : D → List Contacts.Cell) (cell : Contacts.Cell) :
    cell ∈ cellSet L ↔ ∃ d, cell ∈ L d := by
  simp [cellSet]

theorem dedupe_cells_union (k : Fin 3) {q : ℕ}
    (Cls' : (Fin q → Ticket → Prop) → Prop) (R : Bucket q → Prop) (V : ℚ) (hV : 0 ≤ V)
    (hnext : BoxIH Cls' R (fun _ => V)) (H : Fin q → Ticket → Prop)
    (S : Finset Contacts.Cell) (r : ℕ → ℚ)
    (hcls : ∀ f : S → Fin q,
      Cls' (fun i y => H i y ∧ ∀ κ : S, f κ = i → heldBy k y κ.1))
    (hleaf : ∀ (i : Fin q) (S' : Finset Contacts.Cell),
      probability (fun y => H i y ∧ ∀ cell ∈ S', heldBy k y cell) ≤
        probability (H i) * ∏ cell ∈ S', r cell.date) :
    probability (fun b : Bucket q => history H b ∧
        ((∀ cell ∈ S, cell.holds (Event.tapes k b)) ∧ R b)) ≤
      probability (history H) * ((∏ cell ∈ S, ((q : ℚ) * r cell.date)) * V) := by
  have e : probability (fun b : Bucket q => history H b ∧
      ((∀ cell ∈ S, cell.holds (Event.tapes k b)) ∧ R b)) =
      probability (fun b : Bucket q => history H b ∧
        (∀ κ : S, ∃ i, heldBy k (b i) κ.1) ∧ R b) := by
    refine prob_congr fun b => ?_
    constructor
    · rintro ⟨hb, hc, hR⟩
      exact ⟨hb, fun κ => (holds_iff_heldBy k b _).mp (hc κ.1 κ.2), hR⟩
    · rintro ⟨hb, hc, hR⟩
      exact ⟨hb, fun cell hcell => (holds_iff_heldBy k b _).mpr (hc ⟨cell, hcell⟩), hR⟩
  rw [e]
  have := witness_union_rest (K := S) Cls' R V hV hnext H (fun κ y => heldBy k y κ.1)
    (fun κ => r κ.1.date) hcls (fun i S'' => by
      have h1 := hleaf i (S''.map (Function.Embedding.subtype _))
      refine le_trans (le_of_eq (prob_congr fun y => ?_)) (le_trans h1 (le_of_eq ?_))
      · simp
      · rw [Finset.prod_map]; rfl)
  rwa [Finset.prod_coe_sort S (fun cell => (q : ℚ) * r cell.date)] at this

theorem cover_step_dedupe (k : Fin 3) {q : ℕ} {D : Type} [Fintype D] [DecidableEq D]
    (Cls Cls' : (Fin q → Ticket → Prop) → Prop) (tt : D → ℕ) (ss : D → Site) (T : ℕ)
    (hj : ∀ d, tt d ≤ T) (hT : T ≤ 46) (r : ℕ → ℚ) (Rx : Bucket q → Prop)
    (Vn : ((d : D) → BCover (T - tt d)) → ℚ) (hVn : ∀ c, 0 ≤ Vn c)
    (hnext : ∀ c : (d : D) → BCover (T - tt d),
      BoxIH Cls' (fun b : Bucket q => (∀ d, ∀ s ∈ BCover.front (T - tt d) (c d) (tt d) (ss d),
          Joined (Event.tapes k b) (46 - T) T s) ∧ Rx b) (fun _ => Vn c))
    (hcls : ∀ H, Cls H → ∀ (S : Finset Contacts.Cell) (f : S → Fin q),
      Cls' (fun i y => H i y ∧ ∀ κ : S, f κ = i → heldBy k y κ.1))
    (hleaf : ∀ H, Cls H → ∀ (i : Fin q) (S : Finset Contacts.Cell),
      probability (fun y => H i y ∧ ∀ cell ∈ S, heldBy k y cell) ≤
        probability (H i) * ∏ cell ∈ S, r cell.date) :
    BoxIH Cls (fun b : Bucket q => (∀ d,
        Joined (Event.tapes k b) (46 - tt d) (tt d) (ss d)) ∧ Rx b)
      (fun _ => ∑ c : (d : D) → BCover (T - tt d),
        (∏ cell ∈ cellSet (fun d => BCover.cells (T - tt d) (c d) (tt d) (ss d)),
          ((q : ℚ) * r cell.date)) * Vn c) := by
  intro H hH
  set Rc : ((d : D) → BCover (T - tt d)) → Bucket q → Prop := fun c b =>
    (∀ d, ∀ s ∈ BCover.front (T - tt d) (c d) (tt d) (ss d),
      Joined (Event.tapes k b) (46 - T) T s) ∧ Rx b with hRc
  have stepA := prob_le_sum
    (fun b : Bucket q => history H b ∧ ((∀ d,
      Joined (Event.tapes k b) (46 - tt d) (tt d) (ss d)) ∧ Rx b))
    (fun (c : (d : D) → BCover (T - tt d)) (b : Bucket q) => history H b ∧
      ((∀ d, ∀ cell ∈ BCover.cells (T - tt d) (c d) (tt d) (ss d),
        cell.holds (Event.tapes k b)) ∧ Rc c b))
    (by
      rintro b ⟨hb, hJ, hRx⟩
      have key : ∀ d, ∃ c' : BCover (T - tt d),
          (∀ cell ∈ BCover.cells (T - tt d) c' (tt d) (ss d), cell.holds (Event.tapes k b)) ∧
          ∀ s ∈ BCover.front (T - tt d) c' (tt d) (ss d), Joined (Event.tapes k b) (46 - T) T s := by
        intro d
        obtain ⟨c, hc1, hc2⟩ := split_cover (Event.tapes k b) (hJ d) (k := T - tt d)
          (by have := hj d; omega)
        refine ⟨c, fun cell hcell => (hc1 cell hcell).1, fun s hs => ?_⟩
        have e1 : 46 - tt d - (T - tt d) = 46 - T := by have := hj d; omega
        have e2 : tt d + (T - tt d) = T := by have := hj d; omega
        have := hc2 s hs
        rwa [e1, e2] at this
      choose c hc using key
      exact ⟨c, hb, fun d => (hc d).1, fun d => (hc d).2, hRx⟩)
  have stepB : ∀ c : (d : D) → BCover (T - tt d),
      probability (fun b : Bucket q => history H b ∧
        ((∀ d, ∀ cell ∈ BCover.cells (T - tt d) (c d) (tt d) (ss d),
          cell.holds (Event.tapes k b)) ∧ Rc c b)) ≤
        probability (history H) *
          ((∏ cell ∈ cellSet (fun d => BCover.cells (T - tt d) (c d) (tt d) (ss d)),
            ((q : ℚ) * r cell.date)) * Vn c) := by
    intro c
    have e : probability (fun b : Bucket q => history H b ∧
        ((∀ d, ∀ cell ∈ BCover.cells (T - tt d) (c d) (tt d) (ss d),
          cell.holds (Event.tapes k b)) ∧ Rc c b)) =
        probability (fun b : Bucket q => history H b ∧
          ((∀ cell ∈ cellSet (fun d => BCover.cells (T - tt d) (c d) (tt d) (ss d)),
            cell.holds (Event.tapes k b)) ∧ Rc c b)) := by
      refine prob_congr fun b => ?_
      constructor
      · rintro ⟨hb, hc, hR⟩
        exact ⟨hb, fun cell hcell => by
          obtain ⟨d, hd⟩ := (mem_cellSet _ cell).mp hcell
          exact hc d cell hd, hR⟩
      · rintro ⟨hb, hc, hR⟩
        exact ⟨hb, fun d cell hcell => hc cell ((mem_cellSet _ cell).mpr ⟨d, hcell⟩), hR⟩
    rw [e]
    exact dedupe_cells_union k Cls' (Rc c) (Vn c) (hVn c) (hnext c) H _ r
      (hcls H hH _) (hleaf H hH)
  calc probability (fun b : Bucket q => history H b ∧ ((∀ d,
        Joined (Event.tapes k b) (46 - tt d) (tt d) (ss d)) ∧ Rx b))
      ≤ ∑ c : (d : D) → BCover (T - tt d), probability (fun b : Bucket q => history H b ∧
        ((∀ d, ∀ cell ∈ BCover.cells (T - tt d) (c d) (tt d) (ss d),
          cell.holds (Event.tapes k b)) ∧ Rc c b)) := stepA
    _ ≤ ∑ c : (d : D) → BCover (T - tt d), probability (history H) *
        ((∏ cell ∈ cellSet (fun d => BCover.cells (T - tt d) (c d) (tt d) (ss d)),
          ((q : ℚ) * r cell.date)) * Vn c) := Finset.sum_le_sum fun c _ => stepB c
    _ = probability (history H) * ∑ c : (d : D) → BCover (T - tt d),
        (∏ cell ∈ cellSet (fun d => BCover.cells (T - tt d) (c d) (tt d) (ss d)),
          ((q : ℚ) * r cell.date)) * Vn c := by
        rw [Finset.mul_sum]

#print axioms cover_step_dedupe
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
