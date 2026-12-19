import Uniform2754HighSourceOrderedEventWitnessUnion
import Uniform2754HighSourceOrderedEventInduction
/-!
The cover step at the BoxIH level (amine).  Built and axiom-checked (standard axioms only).  No `sorry`.  Additive.

* `group_hist_le`, `witness_union_rest` : `witness_union` with the next level carried: the event `Rest'` is bounded by the next block's `BoxIH` on the grouped boxes `H i and y witnesses f^-1(i)` (class closure `hcls`), value `V`.
* `cover_weight` : `bw s z k c t = (prod over the cells of c of s (date)) * z ^ (number of frontier nodes)`.
* `cover_step` : for one valid day `j`, boundary `T`:
  `BoxIH Cls (Joined (45 - j) (j + 1) Sibling) (bsum (q r) z (T - (j+1)) (j+1))`
  from the next block's `BoxIH Cls'` for every cover `c` (`Rest'_c` = all frontier nodes of `c` Joined from `T`, value `z ^ m_c`), the class closure and the per-helper leaf.
  The pricing identity `m_d marginalises out` is then `sum_bw` at `z = F_T`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section

/-- A single helper ticket witnesses a cell. -/
def heldBy (k : Fin 3) (y : Ticket) : Contacts.Cell → Prop
  | .vis t s => (Event.path k y).site t = s
  | .sent t s => step ((Event.path k y).site t) (!(Event.turn y t)) = s

theorem holds_iff_heldBy (k : Fin 3) {q : ℕ} (b : Bucket q) (cell : Contacts.Cell) :
    cell.holds (Event.tapes k b) ↔ ∃ i, heldBy k (b i) cell := by
  cases cell <;> rfl

theorem group_hist_le {K : Type} [Fintype K] [DecidableEq K] {q : ℕ} (H : Fin q → Ticket → Prop)
    (W : K → Ticket → Prop) (r : K → ℚ)
    (hleaf : ∀ (i : Fin q) (S : Finset K),
      probability (fun y => H i y ∧ ∀ κ ∈ S, W κ y) ≤ probability (H i) * ∏ κ ∈ S, r κ)
    (f : K → Fin q) :
    probability (history (fun i y => H i y ∧ ∀ κ, f κ = i → W κ y)) ≤
      probability (history H) * ∏ κ, r κ := by
  rw [historyProb, historyProb]
  calc ∏ i, probability (fun y => H i y ∧ ∀ κ, f κ = i → W κ y)
      ≤ ∏ i, (probability (H i) * ∏ κ ∈ Finset.univ.filter (fun κ => f κ = i), r κ) := by
        refine Finset.prod_le_prod (fun i _ => probNN _) fun i _ => ?_
        have := hleaf i (Finset.univ.filter fun κ => f κ = i)
        refine le_trans (le_of_eq (prob_congr fun y => ?_)) this
        simp [Finset.mem_filter]
    _ = (∏ i, probability (H i)) * ∏ κ, r κ := by
        rw [Finset.prod_mul_distrib, Finset.prod_fiberwise]

theorem witness_union_rest {K : Type} [Fintype K] [DecidableEq K] {q : ℕ}
    (Cls' : (Fin q → Ticket → Prop) → Prop) (R : Bucket q → Prop) (V : ℚ) (hV : 0 ≤ V)
    (hnext : BoxIH Cls' R (fun _ => V)) (H : Fin q → Ticket → Prop)
    (W : K → Ticket → Prop) (r : K → ℚ)
    (hcls : ∀ f : K → Fin q, Cls' (fun i y => H i y ∧ ∀ κ, f κ = i → W κ y))
    (hleaf : ∀ (i : Fin q) (S : Finset K),
      probability (fun y => H i y ∧ ∀ κ ∈ S, W κ y) ≤ probability (H i) * ∏ κ ∈ S, r κ) :
    probability (fun b : Bucket q => history H b ∧ (∀ κ, ∃ i, W κ (b i)) ∧ R b) ≤
      probability (history H) * ((∏ κ, ((q : ℚ) * r κ)) * V) := by
  have step1 := prob_le_sum (fun b : Bucket q => history H b ∧ (∀ κ, ∃ i, W κ (b i)) ∧ R b)
    (fun (f : K → Fin q) (b : Bucket q) => history H b ∧ (∀ κ, W κ (b (f κ))) ∧ R b)
    (by
      rintro b ⟨hb, hw, hR⟩
      choose f hf using hw
      exact ⟨f, hb, hf, hR⟩)
  have hf : ∀ f : K → Fin q,
      probability (fun b : Bucket q => history H b ∧ (∀ κ, W κ (b (f κ))) ∧ R b) ≤
        (probability (history H) * ∏ κ, r κ) * V := by
    intro f
    have e : probability (fun b : Bucket q => history H b ∧ (∀ κ, W κ (b (f κ))) ∧ R b) =
        probability (fun b : Bucket q =>
          history (fun i y => H i y ∧ ∀ κ, f κ = i → W κ y) b ∧ R b) := by
      refine prob_congr fun b => ?_
      constructor
      · rintro ⟨hb, hw, hR⟩
        exact ⟨fun i => ⟨hb i, fun κ hκ => by subst hκ; exact hw κ⟩, hR⟩
      · rintro ⟨h, hR⟩
        exact ⟨fun i => (h i).1, fun κ => (h (f κ)).2 κ rfl, hR⟩
    rw [e]
    exact le_trans (hnext _ (hcls f)) (mul_le_mul_of_nonneg_right (group_hist_le H W r hleaf f) hV)
  calc probability (fun b : Bucket q => history H b ∧ (∀ κ, ∃ i, W κ (b i)) ∧ R b)
      ≤ ∑ f : K → Fin q, probability (fun b : Bucket q =>
          history H b ∧ (∀ κ, W κ (b (f κ))) ∧ R b) := step1
    _ ≤ ∑ f : K → Fin q, (probability (history H) * ∏ κ, r κ) * V :=
        Finset.sum_le_sum fun f _ => hf f
    _ = probability (history H) * ((∏ κ, ((q : ℚ) * r κ)) * V) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul,
          Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
        push_cast
        ring

theorem cover_weight (s : ℕ → ℚ) (z : ℚ) : ∀ (k : ℕ) (c : BCover k) (t : ℕ) (x : Site),
    bw s z k c t =
      ((BCover.cells k c t x).map (fun (cell : Contacts.Cell) => s cell.date)).prod *
        z ^ (BCover.front k c t x).length := by
  intro k
  induction k with
  | zero =>
    intro c t x
    simp [bw, BCover.cells, BCover.front]
  | succ k ih =>
    intro c t x
    have branch : ∀ (o : Option (BCover k)) (x' : Site),
        (match o with | none => s t | some c' => bw s z k c' (t + 1)) =
          (((match o with
            | none => [Contacts.Cell.sent t x']
            | some c' => BCover.cells k c' (t + 1) x').map (fun (cell : Contacts.Cell) => s cell.date)).prod) *
            z ^ (match o with
              | none => ([] : List Site)
              | some c' => BCover.front k c' (t + 1) x').length := by
      intro o x'
      cases o with
      | none => simp [Contacts.Cell.date]
      | some c' => exact ih c' (t + 1) x'
    simp only [bw, BCover.cells, BCover.front, List.map_append, List.prod_append,
      List.length_append, pow_add]
    have e1 := branch (c false) (step x false)
    have e2 := branch (c true) (step x true)
    revert e1 e2
    cases c false <;> cases c true <;> intro e1 e2 <;> simp only at e1 e2 ⊢ <;>
      (try rw [e1]) <;> (try rw [e2]) <;> simp [Contacts.Cell.date] <;> ring

theorem cover_step (k : Fin 3) (x : Ticket) {q : ℕ}
    (Cls Cls' : (Fin q → Ticket → Prop) → Prop) (j T : ℕ) (hj : j + 1 ≤ T) (hT : T ≤ 46)
    (r : ℕ → ℚ) (z : ℚ) (hz : 0 ≤ z)
    (hnext : ∀ c : BCover (T - (j + 1)),
      BoxIH Cls' (fun b : Bucket q =>
        ∀ s ∈ BCover.front (T - (j + 1)) c (j + 1) (Sibling (Event.path k x) j),
          Joined (Event.tapes k b) (46 - T) T s)
        (fun _ => z ^ (BCover.front (T - (j + 1)) c (j + 1) (Sibling (Event.path k x) j)).length))
    (hcls : ∀ H, Cls H → ∀ c : BCover (T - (j + 1)),
      ∀ f : Fin (BCover.cells (T - (j + 1)) c (j + 1) (Sibling (Event.path k x) j)).length → Fin q,
        Cls' (fun i y => H i y ∧ ∀ κ, f κ = i →
          heldBy k y ((BCover.cells (T - (j + 1)) c (j + 1) (Sibling (Event.path k x) j)).get κ)))
    (hleaf : ∀ H, Cls H → ∀ c : BCover (T - (j + 1)) , ∀ i : Fin q,
      ∀ S : Finset (Fin (BCover.cells (T - (j + 1)) c (j + 1) (Sibling (Event.path k x) j)).length),
        probability (fun y => H i y ∧ ∀ κ ∈ S,
          heldBy k y ((BCover.cells (T - (j + 1)) c (j + 1) (Sibling (Event.path k x) j)).get κ)) ≤
          probability (H i) * ∏ κ ∈ S,
            r ((BCover.cells (T - (j + 1)) c (j + 1) (Sibling (Event.path k x) j)).get κ).date) :
    BoxIH Cls (fun b : Bucket q =>
        Joined (Event.tapes k b) (45 - j) (j + 1) (Sibling (Event.path k x) j))
      (fun _ => bsum (fun t => (q : ℚ) * r t) z (T - (j + 1)) (j + 1)) := by
  intro H hH
  set Rc : BCover (T - (j + 1)) → Bucket q → Prop := fun c b =>
    ∀ s ∈ BCover.front (T - (j + 1)) c (j + 1) (Sibling (Event.path k x) j),
      Joined (Event.tapes k b) (46 - T) T s with hRc
  have stepA := prob_le_sum
    (fun b : Bucket q => history H b ∧
      Joined (Event.tapes k b) (45 - j) (j + 1) (Sibling (Event.path k x) j))
    (fun (c : BCover (T - (j + 1))) (b : Bucket q) => history H b ∧
      ((∀ cell ∈ BCover.cells (T - (j + 1)) c (j + 1) (Sibling (Event.path k x) j),
        cell.holds (Event.tapes k b)) ∧ Rc c b))
    (by
      rintro b ⟨hb, hJ⟩
      obtain ⟨c, hc1, hc2⟩ := split_cover (Event.tapes k b) hJ (k := T - (j + 1)) (by omega)
      refine ⟨c, hb, fun cell hcell => (hc1 cell hcell).1, fun s hs => ?_⟩
      have e1 : 45 - j - (T - (j + 1)) = 46 - T := by omega
      have e2 : j + 1 + (T - (j + 1)) = T := by omega
      have := hc2 s hs
      rwa [e1, e2] at this)
  have stepB : ∀ c : BCover (T - (j + 1)),
      probability (fun b : Bucket q => history H b ∧
        ((∀ cell ∈ BCover.cells (T - (j + 1)) c (j + 1) (Sibling (Event.path k x) j),
          cell.holds (Event.tapes k b)) ∧ Rc c b)) ≤
        probability (history H) *
          ((∏ κ : Fin (BCover.cells (T - (j + 1)) c (j + 1) (Sibling (Event.path k x) j)).length,
            ((q : ℚ) * r ((BCover.cells (T - (j + 1)) c (j + 1) (Sibling (Event.path k x) j)).get κ).date)) *
            z ^ (BCover.front (T - (j + 1)) c (j + 1) (Sibling (Event.path k x) j)).length) := by
    intro c
    set L := BCover.cells (T - (j + 1)) c (j + 1) (Sibling (Event.path k x) j) with hL
    have e : probability (fun b : Bucket q => history H b ∧
        ((∀ cell ∈ L, cell.holds (Event.tapes k b)) ∧ Rc c b)) =
        probability (fun b : Bucket q => history H b ∧
          (∀ κ : Fin L.length, ∃ i, heldBy k (b i) (L.get κ)) ∧ Rc c b) := by
      refine prob_congr fun b => ?_
      constructor
      · rintro ⟨hb, hc, hR⟩
        refine ⟨hb, fun κ => (holds_iff_heldBy k b _).mp (hc _ (List.get_mem L κ)), hR⟩
      · rintro ⟨hb, hc, hR⟩
        refine ⟨hb, fun cell hcell => ?_, hR⟩
        obtain ⟨κ, rfl⟩ := List.mem_iff_get.mp hcell
        exact (holds_iff_heldBy k b _).mpr (hc κ)
    rw [e]
    have := witness_union_rest Cls' (Rc c)
      (z ^ (BCover.front (T - (j + 1)) c (j + 1) (Sibling (Event.path k x) j)).length)
      (pow_nonneg hz _) (hnext c) H (fun κ y => heldBy k y (L.get κ))
      (fun κ => r (L.get κ).date) (hcls H hH c) (hleaf H hH c)
    exact this
  calc probability (fun b : Bucket q => history H b ∧
        Joined (Event.tapes k b) (45 - j) (j + 1) (Sibling (Event.path k x) j))
      ≤ ∑ c : BCover (T - (j + 1)), probability (fun b : Bucket q => history H b ∧
        ((∀ cell ∈ BCover.cells (T - (j + 1)) c (j + 1) (Sibling (Event.path k x) j),
          cell.holds (Event.tapes k b)) ∧ Rc c b)) := stepA
    _ ≤ ∑ c : BCover (T - (j + 1)), probability (history H) *
        ((∏ κ : Fin (BCover.cells (T - (j + 1)) c (j + 1) (Sibling (Event.path k x) j)).length,
          ((q : ℚ) * r ((BCover.cells (T - (j + 1)) c (j + 1) (Sibling (Event.path k x) j)).get κ).date)) *
          z ^ (BCover.front (T - (j + 1)) c (j + 1) (Sibling (Event.path k x) j)).length) :=
        Finset.sum_le_sum fun c _ => stepB c
    _ = probability (history H) * bsum (fun t => (q : ℚ) * r t) z (T - (j + 1)) (j + 1) := by
        rw [← sum_bw (fun t => (q : ℚ) * r t) z (T - (j + 1)) (j + 1), Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [cover_weight (fun t => (q : ℚ) * r t) z (T - (j + 1)) c (j + 1) (Sibling (Event.path k x) j)]
        congr 2
        exact Fin.prod_univ_fun_getElem (BCover.cells (T - (j + 1)) c (j + 1) (Sibling (Event.path k x) j))
          (fun (cell : Contacts.Cell) => (q : ℚ) * r cell.date)

#print axioms cover_step
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
