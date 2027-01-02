import HeavyEarlyMatrix2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace ClosePool.Early

abbrev BatchItem := State × Matrix

def plus (p q : Matrix) : Matrix := fun i c j => (p i c j).add (q i c j)

theorem eval_add (r : Row) (t : ℕ) (s : State) (f : State → ℚ) (p q : Matrix) :
    eval r t s f (plus p q) = eval r t s f p + eval r t s f q := by
  have e := eval_combine r t s f [p,q] id
  rw [List.map_cons,List.map_cons,List.map_nil,List.sum_cons,List.sum_cons,List.sum_nil,add_zero] at e
  exact e

abbrev BatchList := List BatchItem

def merge (acc : BatchList) (v : BatchItem) : BatchList :=
  match acc with
  | [] => [v]
  | (s,p) :: rest =>
    if s = v.1 then (s,plus p v.2) :: rest else v :: acc

def sorted (l : BatchList) := l.mergeSort (fun a b => compare a.1 b.1 != .gt)

def pooled (l : BatchList) := (sorted l).foldl merge []

def total (r : Row) (t : ℕ) (f : State → ℚ) (l : BatchList) :=
  (l.map fun v => eval r t v.1 v.2 f).sum

variable (r : Row) (t : ℕ) (f : State → ℚ)

theorem merge_eq (l : BatchList) (v : BatchItem) :
    total r t f (merge l v) = eval r t v.1 v.2 f + total r t f l := by
  cases l with
  | nil => rfl
  | cons u l =>
    obtain ⟨s,p⟩ := u
    rw [merge]
    split
    · rename_i e
      simp only [total,List.map_cons,List.sum_cons,eval_add,e]
      ring
    · rfl

theorem merged (l acc : BatchList) :
    total r t f (l.foldl merge acc) = total r t f l + total r t f acc := by
  induction l generalizing acc with
  | nil => simp [total]
  | cons v l ih =>
    rw [List.foldl_cons,ih,merge_eq]
    simp only [total,List.map_cons,List.sum_cons]
    ring

theorem pooled_eq (l : BatchList) :
    total r t f (pooled l) = total r t f l := by
  rw [pooled,merged,show total r t f [] = 0 from rfl,add_zero]
  exact ((List.mergeSort_perm _ _).map (fun v : BatchItem => eval r t v.1 v.2 f)).sum_eq

def valid (r : Row) (l : BatchList) := ∀ v ∈ l, Counts r v.1

theorem pooled_ok (l : BatchList) (h : valid r l) : valid r (pooled l) := by
  have fold (xs acc : BatchList) (a : valid r acc) (b : valid r xs) :
      valid r (xs.foldl merge acc) := by
    induction xs generalizing acc with
    | nil => exact a
    | cons x xs ih =>
      rw [List.foldl_cons]
      refine ih _ ?_ (fun v hv => b v (List.mem_cons_of_mem _ hv))
      have hx := b x (by simp)
      cases acc with
      | nil => simpa [merge,valid] using hx
      | cons u acc =>
        obtain ⟨s,p⟩ := u
        rw [merge]
        split
        · intro v hv
          rcases List.mem_cons.mp hv with rfl|hv
          · exact a _ List.mem_cons_self
          · exact a v (List.mem_cons_of_mem _ hv)
        · intro v hv
          rcases List.mem_cons.mp hv with rfl|hv
          · exact hx
          · exact a v hv
  exact fold (sorted l) [] (by simp [valid]) (fun v hv => h v ((List.mergeSort_perm _ _).mem_iff.mp hv))


#print axioms eval_add
#print axioms merge_eq
#print axioms merged
#print axioms pooled_eq
#print axioms pooled_ok
end ClosePool.Early
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
