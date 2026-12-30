import HT3HeapProjection
import HT3HeapPartition

/-! Read both flattened subtrees against one final heap. The proof
recurs on arbitrary shape fuel. Nothing is expanded at fuel nine. -/
namespace Alias29.U2752.Top.HeapReturn
set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {P : Nat → NodeB → Prop} {j k : Nat} {A H : Heap} {st : St}

theorem untouched (f : Nat) (pos : 0 < j) (off : ¬ Below j k) (st : St) (H : Heap) :
    flatten (shape f j) st H k = H k := by
  have ne : k ≠ j := fun eq => off (eq.symm ▸ Below.root)
  induction f generalizing j st H with
  | zero => cases st <;> simp only [shape,flatten,setH,if_neg ne]
  | succ f ih =>
    rw [shape]
    split
    · cases st with
      | tip => rfl
      | join es l r s q =>
        have nl : ¬ Below (2*j) k := fun h => off (h.parent pos (.inl rfl))
        have nr : ¬ Below (2*j+1) k := fun h => off (h.parent pos (.inr rfl))
        rw [flatten,ih (by omega) nr r _ (fun e => nr (e.symm ▸ Below.root)),
          ih (by omega) nl l _ (fun e => nl (e.symm ▸ Below.root)),
          setH,if_neg ne]
    · cases st <;> simp only [flatten,setH,if_neg ne]

def Readback (P : Nat → NodeB → Prop) (A : Heap) (j : Nat) (st : St) : Prop :=
  (A j).es = st.es ∧ ∀ k, Below j k → k < 824 → Frame P A k

private theorem tip_read (last : 412 ≤ j) (rep : Aligned P (.tip j) st)
    (eq : A j = flatten (.tip j) st H j) : Readback P A j st := by
  cases st with
  | join => exact False.elim rep
  | tip es =>
    rw [flatten,setH,if_pos rfl] at eq
    refine ⟨by rw [eq]; rfl,?_⟩
    intro k h hi
    have e := h.tip last hi
    subst k
    exact ⟨by rw [eq]; exact rep,by rw [eq],by rw [eq],by rw [eq]; exact fun _ => ⟨rfl,rfl⟩,
      fun lt => False.elim (Nat.not_lt_of_ge last lt)⟩

private theorem join_read {l r : St} {es : List Ent} {s : Nat} {q : List (Nat × Nat)}
    (small : j < 412) (node : P j ⟨es,s,q,0,[]⟩) (links : Links es l.es r.es)
    (eq : A j = ⟨es,s,q,0,[]⟩)
    (left : Readback P A (2*j) l) (right : Readback P A (2*j+1) r) :
    Readback P A j (.join es l r s q) := by
  refine ⟨by rw [eq]; rfl,?_⟩
  intro k h hi
  rcases h.split with e | hl | hr
  · subst k
    refine ⟨by rw [eq]; exact node,by rw [eq],by rw [eq],
      fun ge => False.elim (Nat.not_lt_of_ge ge small),?_⟩
    intro _
    rw [eq,left.1,right.1]
    exact links
  · exact left.2 k hl hi
  · exact right.2 k hr hi

theorem readback (f : Nat) (pos : 0 < j) (deep : 412 ≤ j * 2^f)
    (rep : Aligned P (shape f j) st)
    (same : ∀ k, Below j k → A k = flatten (shape f j) st H k) : Readback P A j st := by
  induction f generalizing j st H with
  | zero =>
    simp only [Nat.pow_zero,Nat.mul_one] at deep
    rw [shape] at rep same
    exact tip_read deep rep (same j .root)
  | succ f ih =>
    rw [shape] at rep same
    by_cases small : j < 412
    · rw [if_pos small] at rep same
      cases st with
      | tip => exact False.elim rep
      | join es l r s q =>
        obtain ⟨node,links,hl,hr⟩ := rep
        simp only [flatten] at same
        let H₀ := setH H j ⟨es,s,q,0,[]⟩
        have root := same j .root
        have nl : ¬ Below (2*j) j := fun h => by have := h.lower; omega
        have nr : ¬ Below (2*j+1) j := fun h => by have := h.lower; omega
        rw [untouched f (by omega) nr,untouched f (by omega) nl,setH,if_pos rfl] at root
        refine join_read small node links root (ih (H := H₀) (by omega) (fuel deep).1 hl ?_)
          (ih (H := flatten (shape f (2*j)) l H₀) (by omega) (fuel deep).2 hr ?_)
        · intro i h
          rw [same i (h.parent pos (.inl rfl)),untouched f (by omega) (h.siblings pos)]
        · exact fun i h => same i (h.parent pos (.inr rfl))
    · rw [if_neg small] at rep same
      exact tip_read (by omega) rep (same j .root)

def initialHeap (x : Half) : Heap :=
  flatten rootShapes.2 x.r (flatten rootShapes.1 x.l (fun _ => emptyNode))

theorem frames (x : Half) (l : Aligned P rootShapes.1 x.l) (r : Aligned P rootShapes.2 x.r)
    (lo : 2 ≤ k) (hi : k < 824) : Frame P (initialHeap x) k := by
  rcases roots lo with left | right
  · refine (readback (A := initialHeap x) (H := fun _ => emptyNode) (j := 2) 9
      (by decide) (by decide) l ?_).2 k left hi
    intro i h
    exact untouched 9 (j := 3) (by decide) (Below.siblings (j := 1) (by decide) h) x.r _
  · exact (readback (A := initialHeap x) (H := flatten rootShapes.1 x.l (fun _ => emptyNode))
      (j := 3) 9 (by decide) (by decide) r (fun _ _ => rfl)).2 k right hi

end Alias29.U2752.Top.HeapReturn
