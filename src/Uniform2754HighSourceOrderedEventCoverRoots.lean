import Uniform2754HighSourceOrderedEventCoverDays
/-!
Covers of root nodes (amine).  Built and axiom-checked (standard axioms only).  No `sorry`.  Additive.

`cover_step_roots` : roots `d : D` with their own date `tt d` and site `ss d`, valid when `Joined (46 - tt d) (tt d) (ss d)`; the extra event `Rx` (the later roots) rides along with price `W`.  One boundary `T` (`tt d <= T <= 46`).  Value `(prod_d bsum (q r) z (T - tt d) (tt d)) * W` from the next level `BoxIH Cls'` for the frontier family (price `z^m` per frontier node, times `W`).  `cover_step_days` is the case `tt = j + 1`, `ss = Sibling`, `Rx = True`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section

theorem cover_step_roots (k : Fin 3) {q : ℕ} {D : Type} [Fintype D] [DecidableEq D]
    (Cls Cls' : (Fin q → Ticket → Prop) → Prop) (tt : D → ℕ) (ss : D → Site) (T : ℕ)
    (hj : ∀ d, tt d ≤ T) (hT : T ≤ 46) (r : ℕ → ℚ) (z : ℚ) (hz : 0 ≤ z) (Rx : Bucket q → Prop) (W : ℚ) (hW : 0 ≤ W)
    (hnext : ∀ c : (d : D) → BCover (T - tt d),
      BoxIH Cls' (fun b : Bucket q => (∀ d, ∀ s ∈ BCover.front (T - tt d) (c d) (tt d)
          (ss d), Joined (Event.tapes k b) (46 - T) T s) ∧ Rx b)
        (fun _ => (∏ d, z ^ (BCover.front (T - tt d) (c d) (tt d)
          (ss d)).length) * W))
    (hcls : ∀ H, Cls H → ∀ c : (d : D) → BCover (T - tt d),
      ∀ f : (Σ d, Fin (BCover.cells (T - tt d) (c d) (tt d)
          (ss d)).length) → Fin q,
        Cls' (fun i y => H i y ∧ ∀ κ, f κ = i →
          heldBy k y ((BCover.cells (T - tt κ.1) (c κ.1) (tt κ.1)
            (ss κ.1)).get κ.2)))
    (hleaf : ∀ H, Cls H → ∀ c : (d : D) → BCover (T - tt d), ∀ i : Fin q,
      ∀ S : Finset (Σ d, Fin (BCover.cells (T - tt d) (c d) (tt d)
          (ss d)).length),
        probability (fun y => H i y ∧ ∀ κ ∈ S,
          heldBy k y ((BCover.cells (T - tt κ.1) (c κ.1) (tt κ.1)
            (ss κ.1)).get κ.2)) ≤
          probability (H i) * ∏ κ ∈ S,
            r ((BCover.cells (T - tt κ.1) (c κ.1) (tt κ.1)
              (ss κ.1)).get κ.2).date) :
    BoxIH Cls (fun b : Bucket q => (∀ d,
        Joined (Event.tapes k b) (46 - tt d) (tt d) (ss d)) ∧ Rx b)
      (fun _ => (∏ d, bsum (fun t => (q : ℚ) * r t) z (T - tt d) (tt d)) * W) := by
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
          (∀ cell ∈ BCover.cells (T - tt d) c' (tt d) (ss d),
            cell.holds (Event.tapes k b)) ∧
          ∀ s ∈ BCover.front (T - tt d) c' (tt d) (ss d),
            Joined (Event.tapes k b) (46 - T) T s := by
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
          ((∏ κ : (Σ d, Fin (BCover.cells (T - tt d) (c d) (tt d)
              (ss d)).length),
            ((q : ℚ) * r ((BCover.cells (T - tt κ.1) (c κ.1) (tt κ.1)
              (ss κ.1)).get κ.2).date)) *
            ((∏ d, z ^ (BCover.front (T - tt d) (c d) (tt d)
              (ss d)).length) * W)) := by
    intro c
    exact days_cells_union k Cls' (Rc c)
      ((∏ d, z ^ (BCover.front (T - tt d) (c d) (tt d)
        (ss d)).length) * W)
      (mul_nonneg (Finset.prod_nonneg fun d _ => pow_nonneg hz _) hW) (hnext c) H
      (fun d => BCover.cells (T - tt d) (c d) (tt d) (ss d)) r
      (hcls H hH c) (hleaf H hH c)
  have hsum : ∑ c : (d : D) → BCover (T - tt d),
      ((∏ κ : (Σ d, Fin (BCover.cells (T - tt d) (c d) (tt d) (ss d)).length),
        ((q : ℚ) * r ((BCover.cells (T - tt κ.1) (c κ.1) (tt κ.1) (ss κ.1)).get κ.2).date)) *
        ∏ d, z ^ (BCover.front (T - tt d) (c d) (tt d) (ss d)).length) =
      ∏ d, bsum (fun t => (q : ℚ) * r t) z (T - tt d) (tt d) := by
    rw [← Finset.prod_congr rfl (fun d _ => (sum_bw (fun t => (q : ℚ) * r t) z
      (T - tt d) (tt d))), Fintype.prod_sum (fun d (c : BCover (T - tt d)) =>
        bw (fun t => (q : ℚ) * r t) z (T - tt d) c (tt d))]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Fintype.prod_sigma, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun d _ => ?_
    rw [cover_weight (fun t => (q : ℚ) * r t) z (T - tt d) (c d) (tt d) (ss d)]
    congr 1
    exact Fin.prod_univ_fun_getElem (BCover.cells (T - tt d) (c d) (tt d) (ss d))
      (fun (cell : Contacts.Cell) => (q : ℚ) * r cell.date)
  calc probability (fun b : Bucket q => history H b ∧ ((∀ d,
        Joined (Event.tapes k b) (46 - tt d) (tt d) (ss d)) ∧ Rx b))
      ≤ ∑ c : (d : D) → BCover (T - tt d), probability (fun b : Bucket q => history H b ∧
        ((∀ d, ∀ cell ∈ BCover.cells (T - tt d) (c d) (tt d) (ss d),
          cell.holds (Event.tapes k b)) ∧ Rc c b)) := stepA
    _ ≤ ∑ c : (d : D) → BCover (T - tt d), probability (history H) *
        ((∏ κ : (Σ d, Fin (BCover.cells (T - tt d) (c d) (tt d) (ss d)).length),
            ((q : ℚ) * r ((BCover.cells (T - tt κ.1) (c κ.1) (tt κ.1)
              (ss κ.1)).get κ.2).date)) *
          ((∏ d, z ^ (BCover.front (T - tt d) (c d) (tt d) (ss d)).length) * W)) :=
        Finset.sum_le_sum fun c _ => stepB c
    _ = probability (history H) * ((∏ d, bsum (fun t => (q : ℚ) * r t) z (T - tt d) (tt d)) * W) := by
        rw [← hsum, Finset.sum_mul, ← Finset.mul_sum]
        refine congrArg _ (Finset.sum_congr rfl fun c _ => ?_)
        ring

#print axioms cover_step_roots
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
