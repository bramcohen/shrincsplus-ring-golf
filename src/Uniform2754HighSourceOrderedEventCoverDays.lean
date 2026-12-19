import Uniform2754HighSourceOrderedEventCoverStep
/-!
Several days per block (amine).  Built and axiom-checked (standard axioms only).  No `sorry`.  Additive.

`cover_step_days` : days `d : D` (finite) with dates `j d`, all valid in the same block with boundary `T`.  Union over the tuple of covers `c : forall d, BCover (T - (j d + 1))`; the cells of all days are one family `K = Sigma d, Fin (cells (c d)).length`, so one helper may witness cells of several days (the per-helper leaf prices the joint set).  The value is the product over days of the per-day generating functions:
  `BoxIH Cls (forall d, Joined (45 - j d) (j d + 1) Sibling) (prod_d bsum (q r) z (T - (j d + 1)) (j d + 1))`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section

/-- The grouped-witness bound for an arbitrary family of cell lists (opaque `L`). -/
theorem days_cells_union (k : Fin 3) {q : ℕ} {D : Type} [Fintype D] [DecidableEq D]
    (Cls' : (Fin q → Ticket → Prop) → Prop) (R : Bucket q → Prop) (V : ℚ) (hV : 0 ≤ V)
    (hnext : BoxIH Cls' R (fun _ => V)) (H : Fin q → Ticket → Prop)
    (L : D → List Contacts.Cell) (r : ℕ → ℚ)
    (hcls : ∀ f : (Σ d, Fin (L d).length) → Fin q,
      Cls' (fun i y => H i y ∧ ∀ κ, f κ = i → heldBy k y ((L κ.1).get κ.2)))
    (hleaf : ∀ (i : Fin q) (S : Finset (Σ d, Fin (L d).length)),
      probability (fun y => H i y ∧ ∀ κ ∈ S, heldBy k y ((L κ.1).get κ.2)) ≤
        probability (H i) * ∏ κ ∈ S, r ((L κ.1).get κ.2).date) :
    probability (fun b : Bucket q => history H b ∧
        ((∀ d, ∀ cell ∈ L d, cell.holds (Event.tapes k b)) ∧ R b)) ≤
      probability (history H) *
        ((∏ κ : (Σ d, Fin (L d).length), ((q : ℚ) * r ((L κ.1).get κ.2).date)) * V) := by
  have e : probability (fun b : Bucket q => history H b ∧
      ((∀ d, ∀ cell ∈ L d, cell.holds (Event.tapes k b)) ∧ R b)) =
      probability (fun b : Bucket q => history H b ∧
        (∀ κ : (Σ d, Fin (L d).length), ∃ i, heldBy k (b i) ((L κ.1).get κ.2)) ∧ R b) := by
    refine prob_congr fun b => ?_
    constructor
    · rintro ⟨hb, hc, hR⟩
      exact ⟨hb, fun κ => (holds_iff_heldBy k b _).mp (hc κ.1 _ (List.get_mem _ κ.2)), hR⟩
    · rintro ⟨hb, hc, hR⟩
      refine ⟨hb, fun d cell hcell => ?_, hR⟩
      obtain ⟨κ, rfl⟩ := List.mem_iff_get.mp hcell
      exact (holds_iff_heldBy k b _).mpr (hc ⟨d, κ⟩)
  rw [e]
  exact witness_union_rest (K := Σ d, Fin (L d).length) Cls' R V hV hnext H (fun κ y => heldBy k y ((L κ.1).get κ.2))
    (fun κ => r ((L κ.1).get κ.2).date) hcls hleaf

theorem cover_step_days (k : Fin 3) (x : Ticket) {q : ℕ} {D : Type} [Fintype D] [DecidableEq D]
    (Cls Cls' : (Fin q → Ticket → Prop) → Prop) (j : D → ℕ) (T : ℕ)
    (hj : ∀ d, j d + 1 ≤ T) (hT : T ≤ 46) (r : ℕ → ℚ) (z : ℚ) (hz : 0 ≤ z)
    (hnext : ∀ c : (d : D) → BCover (T - (j d + 1)),
      BoxIH Cls' (fun b : Bucket q => ∀ d, ∀ s ∈ BCover.front (T - (j d + 1)) (c d) (j d + 1)
          (Sibling (Event.path k x) (j d)), Joined (Event.tapes k b) (46 - T) T s)
        (fun _ => ∏ d, z ^ (BCover.front (T - (j d + 1)) (c d) (j d + 1)
          (Sibling (Event.path k x) (j d))).length))
    (hcls : ∀ H, Cls H → ∀ c : (d : D) → BCover (T - (j d + 1)),
      ∀ f : (Σ d, Fin (BCover.cells (T - (j d + 1)) (c d) (j d + 1)
          (Sibling (Event.path k x) (j d))).length) → Fin q,
        Cls' (fun i y => H i y ∧ ∀ κ, f κ = i →
          heldBy k y ((BCover.cells (T - (j κ.1 + 1)) (c κ.1) (j κ.1 + 1)
            (Sibling (Event.path k x) (j κ.1))).get κ.2)))
    (hleaf : ∀ H, Cls H → ∀ c : (d : D) → BCover (T - (j d + 1)), ∀ i : Fin q,
      ∀ S : Finset (Σ d, Fin (BCover.cells (T - (j d + 1)) (c d) (j d + 1)
          (Sibling (Event.path k x) (j d))).length),
        probability (fun y => H i y ∧ ∀ κ ∈ S,
          heldBy k y ((BCover.cells (T - (j κ.1 + 1)) (c κ.1) (j κ.1 + 1)
            (Sibling (Event.path k x) (j κ.1))).get κ.2)) ≤
          probability (H i) * ∏ κ ∈ S,
            r ((BCover.cells (T - (j κ.1 + 1)) (c κ.1) (j κ.1 + 1)
              (Sibling (Event.path k x) (j κ.1))).get κ.2).date) :
    BoxIH Cls (fun b : Bucket q => ∀ d,
        Joined (Event.tapes k b) (45 - j d) (j d + 1) (Sibling (Event.path k x) (j d)))
      (fun _ => ∏ d, bsum (fun t => (q : ℚ) * r t) z (T - (j d + 1)) (j d + 1)) := by
  intro H hH
  set Rc : ((d : D) → BCover (T - (j d + 1))) → Bucket q → Prop := fun c b =>
    ∀ d, ∀ s ∈ BCover.front (T - (j d + 1)) (c d) (j d + 1) (Sibling (Event.path k x) (j d)),
      Joined (Event.tapes k b) (46 - T) T s with hRc
  have stepA := prob_le_sum
    (fun b : Bucket q => history H b ∧ ∀ d,
      Joined (Event.tapes k b) (45 - j d) (j d + 1) (Sibling (Event.path k x) (j d)))
    (fun (c : (d : D) → BCover (T - (j d + 1))) (b : Bucket q) => history H b ∧
      ((∀ d, ∀ cell ∈ BCover.cells (T - (j d + 1)) (c d) (j d + 1) (Sibling (Event.path k x) (j d)),
        cell.holds (Event.tapes k b)) ∧ Rc c b))
    (by
      rintro b ⟨hb, hJ⟩
      have key : ∀ d, ∃ c' : BCover (T - (j d + 1)),
          (∀ cell ∈ BCover.cells (T - (j d + 1)) c' (j d + 1) (Sibling (Event.path k x) (j d)),
            cell.holds (Event.tapes k b)) ∧
          ∀ s ∈ BCover.front (T - (j d + 1)) c' (j d + 1) (Sibling (Event.path k x) (j d)),
            Joined (Event.tapes k b) (46 - T) T s := by
        intro d
        obtain ⟨c, hc1, hc2⟩ := split_cover (Event.tapes k b) (hJ d) (k := T - (j d + 1))
          (by have := hj d; omega)
        refine ⟨c, fun cell hcell => (hc1 cell hcell).1, fun s hs => ?_⟩
        have e1 : 45 - j d - (T - (j d + 1)) = 46 - T := by have := hj d; omega
        have e2 : j d + 1 + (T - (j d + 1)) = T := by have := hj d; omega
        have := hc2 s hs
        rwa [e1, e2] at this
      choose c hc using key
      exact ⟨c, hb, fun d => (hc d).1, fun d => (hc d).2⟩)
  have stepB : ∀ c : (d : D) → BCover (T - (j d + 1)),
      probability (fun b : Bucket q => history H b ∧
        ((∀ d, ∀ cell ∈ BCover.cells (T - (j d + 1)) (c d) (j d + 1) (Sibling (Event.path k x) (j d)),
          cell.holds (Event.tapes k b)) ∧ Rc c b)) ≤
        probability (history H) *
          ((∏ κ : (Σ d, Fin (BCover.cells (T - (j d + 1)) (c d) (j d + 1)
              (Sibling (Event.path k x) (j d))).length),
            ((q : ℚ) * r ((BCover.cells (T - (j κ.1 + 1)) (c κ.1) (j κ.1 + 1)
              (Sibling (Event.path k x) (j κ.1))).get κ.2).date)) *
            ∏ d, z ^ (BCover.front (T - (j d + 1)) (c d) (j d + 1)
              (Sibling (Event.path k x) (j d))).length) := by
    intro c
    exact days_cells_union k Cls' (Rc c)
      (∏ d, z ^ (BCover.front (T - (j d + 1)) (c d) (j d + 1)
        (Sibling (Event.path k x) (j d))).length)
      (Finset.prod_nonneg fun d _ => pow_nonneg hz _) (hnext c) H
      (fun d => BCover.cells (T - (j d + 1)) (c d) (j d + 1) (Sibling (Event.path k x) (j d))) r
      (hcls H hH c) (hleaf H hH c)
  calc probability (fun b : Bucket q => history H b ∧ ∀ d,
        Joined (Event.tapes k b) (45 - j d) (j d + 1) (Sibling (Event.path k x) (j d)))
      ≤ ∑ c : (d : D) → BCover (T - (j d + 1)), probability (fun b : Bucket q => history H b ∧
        ((∀ d, ∀ cell ∈ BCover.cells (T - (j d + 1)) (c d) (j d + 1) (Sibling (Event.path k x) (j d)),
          cell.holds (Event.tapes k b)) ∧ Rc c b)) := stepA
    _ ≤ ∑ c : (d : D) → BCover (T - (j d + 1)), probability (history H) *
        ((∏ κ : (Σ d, Fin (BCover.cells (T - (j d + 1)) (c d) (j d + 1)
              (Sibling (Event.path k x) (j d))).length),
            ((q : ℚ) * r ((BCover.cells (T - (j κ.1 + 1)) (c κ.1) (j κ.1 + 1)
              (Sibling (Event.path k x) (j κ.1))).get κ.2).date)) *
          ∏ d, z ^ (BCover.front (T - (j d + 1)) (c d) (j d + 1)
            (Sibling (Event.path k x) (j d))).length) :=
        Finset.sum_le_sum fun c _ => stepB c
    _ = probability (history H) * ∏ d, bsum (fun t => (q : ℚ) * r t) z (T - (j d + 1)) (j d + 1) := by
        rw [← Finset.mul_sum]
        congr 1
        rw [← Finset.prod_congr rfl (fun d _ => (sum_bw (fun t => (q : ℚ) * r t) z
          (T - (j d + 1)) (j d + 1))), Fintype.prod_sum (fun d (c : BCover (T - (j d + 1))) =>
            bw (fun t => (q : ℚ) * r t) z (T - (j d + 1)) c (j d + 1))]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Fintype.prod_sigma, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun d _ => ?_
        rw [cover_weight (fun t => (q : ℚ) * r t) z (T - (j d + 1)) (c d) (j d + 1)
          (Sibling (Event.path k x) (j d))]
        congr 1
        exact Fin.prod_univ_fun_getElem (BCover.cells (T - (j d + 1)) (c d) (j d + 1)
          (Sibling (Event.path k x) (j d))) (fun (cell : Contacts.Cell) => (q : ℚ) * r cell.date)

#print axioms cover_step_days
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
