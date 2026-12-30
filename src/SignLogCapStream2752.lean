import SignLogOrders2752

/-! See docs/reduction/SignLogCapStream2752.md. -/
namespace Uniform2752.GiveUp.LogRows.Orders.Stream
open ShrincsGolfCandidate.Match (disc newp)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

/-- An emission has one traversal endpoint and a continuation for every
possible resumption. The state may include a remaining traversal budget. -/
structure Model (S U : Type) where
  emit : S → Index → U → Prop
  resume : U → S → Prop

variable {S U : Type} {r : Model S U} {P Q : S → Prop} {s : S}
    {xs ys : List Index} {n : ℕ}

inductive Run (r : Model S U) (P : S → Prop) : S → ℕ → List Index → Prop where
  | cut {s : S} {xs : List Index} : Run r P s 0 xs
  | endAt {s : S} {n : ℕ} (done : P s) : Run r P s n []
  | step {s : S} {n : ℕ} {x : Index} {xs : List Index} {u : U} (hit : r.emit s x u)
      (more : ∀ t, r.resume u t → Run r P t n xs) : Run r P s (n+1) (x::xs)

theorem Run.thenRun (front : Run r P s n xs)
    (back : ∀ t, P t → Run r Q t (n - xs.length) ys) :
    Run r Q s n (xs ++ ys) := by
  induction front with
  | cut => exact .cut
  | endAt done => exact back _ done
  | @step s n x xs u hit more ih =>
    refine .step hit (fun t resumed => ih t resumed ?_)
    simpa only [List.length_cons,Nat.succ_sub_succ_eq_sub] using back

def Complete (r : Model S U) (s : S) (xs : List Index) :=
  Run r (fun _ => True) s xs.length xs

theorem Run.complete (a : Run r P s n xs) : Complete r s (xs.take n) := by
  unfold Complete
  induction a with
  | cut => exact .cut
  | endAt => rw [List.take_nil]; exact .endAt trivial
  | step hit _ ih =>
    rw [List.take_succ_cons,List.length_cons]
    exact .step hit ih

theorem Complete.head {x : Index} (a : Complete r s (x::xs)) :
    ∃ u, r.emit s x u ∧ ∀ t, r.resume u t → Complete r t xs := by
  unfold Complete at a
  rw [List.length_cons] at a
  cases a with
  | step hit more => exact ⟨_,hit,more⟩

noncomputable def block (root : Root) (j : ℕ) :=
  (newp root.agree root.left root.right j).map pack

noncomputable def prefixList (root : Root) (j : ℕ) :=
  (disc root.agree root.left root.right j).map pack

theorem next (root : Root) (j : ℕ) :
    prefixList root (j+1) = prefixList root j ++ block root j := by
  simp only [prefixList,block,disc,List.map_append]

def Rounds (r : Model S U) (root : Root) (i : Fin 4) (A : ℕ → S → Prop) : Prop :=
  ∀ j, j < 2 * width i.val → ∀ t, A j t →
    Run r (A (j+1)) t (offers i.val - (prefixList root j).length) (block root j)

theorem Rounds.run {root : Root} {i : Fin 4} {A : ℕ → S → Prop}
    (rounds : Rounds r root i A) (start : A 0 s) (j : ℕ) (lim : j ≤ 2 * width i.val) :
    Run r (A j) s (offers i.val) (prefixList root j) := by
  induction j with
  | zero => exact .endAt start
  | succ j ih =>
    rw [next]
    exact (ih (Nat.le_of_succ_le lim)).thenRun (rounds j lim)

theorem Rounds.complete {root : Root} {i : Fin 4} {A : ℕ → S → Prop}
    (rounds : Rounds r root i A) (start : A 0 s) : Complete r s (root.order i) :=
  (rounds.run start (2 * width i.val) (Nat.le_refl _)).complete

end Uniform2752.GiveUp.LogRows.Orders.Stream
