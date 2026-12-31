import Uniform2752ReaderIssueBucket

/-! ReaderIssueBuckets2752 §3. The left supplier at step 2j scans
strictly earlier right slots. The right supplier at step 2j+1 also
sees the new left slot. Thus the diagonal belongs to the right step. -/
namespace Uniform2752.Reuse.Mask.LogRows.Indexed
set_option autoImplicit false

def strip (j : ℕ) :=
  (List.range j).map (fun k => (j,k)) ++ (List.range (j+1)).map (fun k => (k,j))

theorem strip_iff (j i k : ℕ) : (i,k) ∈ strip j ↔ max i k = j := by
  simp [strip, List.mem_map]
  omega

def square : ℕ → List (ℕ × ℕ)
  | 0 => []
  | j+1 => square j ++ strip j

theorem square_iff (n i k : ℕ) : (i,k) ∈ square n ↔ i < n ∧ k < n := by
  induction n with
  | zero => simp [square]
  | succ n ih => rw [square,List.mem_append,ih,strip_iff]; omega

theorem strip_nodup (j : ℕ) : (strip j).Nodup := by
  refine List.nodup_append.mpr ⟨List.nodup_range.map (fun _ _ h => (Prod.mk.inj h).2),
    List.nodup_range.map (fun _ _ h => (Prod.mk.inj h).1), ?_⟩
  intro p hp q hq e
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hp
  obtain ⟨l,_,rfl⟩ := List.mem_map.mp hq
  exact Nat.ne_of_lt (List.mem_range.mp hk) (Prod.mk.inj e).2

theorem square_nodup (n : ℕ) : (square n).Nodup := by
  induction n with
  | zero => simp [square]
  | succ j ih =>
    refine List.nodup_append.mpr ⟨ih,strip_nodup j,?_⟩
    rintro ⟨i,k⟩ hp _ hq rfl
    rw [square_iff] at hp
    rw [strip_iff] at hq
    omega

variable {K : Type} [DecidableEq K] (left right : ℕ → K)

def agree (p : ℕ × ℕ) := decide (left p.1 = right p.2)

def scan (j : ℕ) :=
  ((chain right (List.range j) (left j)).map (fun k => (j,k))) ++
  ((chain left (List.range (j+1)) (right j)).map (fun k => (k,j)))

theorem scan_eq (j : ℕ) : scan left right j = (strip j).filter (agree left right) := by
  simp only [scan, chain, strip, List.filter_append, List.filter_map, Function.comp_def, agree]
  simp [eq_comm]

def indexed : ℕ → List (ℕ × ℕ)
  | 0 => []
  | j+1 => indexed j ++ scan left right j

theorem exact_order (n : ℕ) :
    indexed left right n = (square n).filter (agree left right) := by
  induction n with
  | zero => rfl
  | succ j ih => rw [indexed, square, List.filter_append, ih, scan_eq]

theorem first_offers (n cap : ℕ) (enough : cap ≤ ((square n).filter (agree left right)).length) :
    ((indexed left right n).take cap).length = cap ∧
    (indexed left right n).take cap = ((square n).filter (agree left right)).take cap := by
  rw [exact_order, List.length_take, Nat.min_eq_left enough]
  exact ⟨rfl,rfl⟩

end Uniform2752.Reuse.Mask.LogRows.Indexed
