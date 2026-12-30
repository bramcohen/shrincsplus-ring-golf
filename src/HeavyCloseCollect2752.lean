import HeavyCloseCounts2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace ClosePool

abbrev Parcels := List Parcel

def merge (acc : Parcels) (v : Parcel) : Parcels :=
  match acc with
  | [] => [v]
  | (s,p) :: rest =>
    if s = v.1 then (s,p.add v.2) :: rest else v :: acc

def sorted (l : Parcels) := l.mergeSort (fun a b => compare a.1 b.1 != .gt)

def pooled (l : Parcels) := (sorted l).foldl merge []

def total (r : Row) (t : ℕ) (f : State → ℚ) (l : Parcels) :=
  (l.map fun v => linear r t v.1 v.2 f).sum

variable (r : Row) (t : ℕ) (f : State → ℚ)

theorem merge_eq (l : Parcels) (v : Parcel) :
    total r t f (merge l v) = linear r t v.1 v.2 f + total r t f l := by
  cases l with
  | nil => rfl
  | cons u l =>
    obtain ⟨s,p⟩ := u
    rw [merge]
    split
    · rename_i e
      simp only [total,List.map_cons,List.sum_cons,linear_add,e]
      ring
    · rfl

theorem merged (l acc : Parcels) :
    total r t f (l.foldl merge acc) = total r t f l + total r t f acc := by
  induction l generalizing acc with
  | nil => simp [total]
  | cons v l ih =>
    rw [List.foldl_cons,ih,merge_eq]
    simp only [total,List.map_cons,List.sum_cons]
    ring

theorem pooled_eq (l : Parcels) :
    total r t f (pooled l) = total r t f l := by
  rw [pooled,merged,show total r t f [] = 0 from rfl,add_zero]
  exact ((List.mergeSort_perm _ _).map (fun v : Parcel => linear r t v.1 v.2 f)).sum_eq

def valid (r : Row) (l : Parcels) := ∀ v ∈ l, Counts r v.1

theorem pooled_ok (l : Parcels) (h : valid r l) : valid r (pooled l) := by
  have fold (xs acc : Parcels) (a : valid r acc) (b : valid r xs) :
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

#print axioms merge_eq
#print axioms merged
#print axioms pooled_eq
#print axioms pooled_ok
end ClosePool
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
