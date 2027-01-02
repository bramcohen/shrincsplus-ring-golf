import HeavyStreamKeys2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false

namespace ClosePool.Stream

variable (r : Row) (t : ℕ) (f : State → ℚ)

set_option maxHeartbeats 1300000

def atKeys (a : Store) (ks : List ℕ) := total r t f (ks.flatMap (lookup a))

theorem at_cons (a : Store) (i : ℕ) (ks : List ℕ) :
    atKeys r t f a (i :: ks) = total r t f (lookup a i) + atKeys r t f a ks := by
  simp [atKeys,total]

theorem absent (a : Store) (v : Parcel) (ks : List ℕ) (h : key v.1 ∉ ks) :
    atKeys r t f (push a v) ks = atKeys r t f a ks := by
  induction ks with
  | nil => rfl
  | cons i ks ih =>
    have m := List.not_mem_cons.mp h
    rw [at_cons,at_cons r t f a,away _ _ _ (Ne.symm m.1),ih m.2]

theorem present (a : Store) (v : Parcel) (ks : List ℕ) (nd : ks.Nodup)
    (h : key v.1 ∈ ks) :
    atKeys r t f (push a v) ks = linear r t v.1 v.2 f + atKeys r t f a ks := by
  induction ks with
  | nil => simp at h
  | cons i ks ih =>
    obtain ⟨no,tail⟩ := List.nodup_cons.mp nd
    rw [at_cons,at_cons r t f a]
    rcases List.mem_cons.mp h with e|m
    · subst i
      rw [here,merge_eq,absent r t f a v ks no,add_assoc]
    have ne : i ≠ key v.1 := fun e => no (e.symm ▸ m)
    rw [away _ _ _ ne,ih tail m,add_left_comm]

def contents (a : Store) := a.keys.flatMap (lookup a)
def build (xs : Parcels) := contents (xs.foldl push {})

theorem push_eq {a : Store} (h : Good a) (v : Parcel) :
    total r t f (contents (push a v)) =
      linear r t v.1 v.2 f + total r t f (contents a) := by
  change atKeys r t f (push a v) (push a v).keys = _ + atKeys r t f a a.keys
  rw [keys_eq h v]
  split
  · rename_i m
    exact present r t f a v _ h.1 m
  rename_i ne
  have nil : lookup a (key v.1) = [] := by
    by_contra bad
    exact ne ((h.2 _).mpr bad)
  rw [at_cons,here,nil,absent r t f a v _ ne]
  simp [merge,total]

theorem fold_eq {a : Store} (h : Good a) (xs : Parcels) :
    total r t f (contents (xs.foldl push a)) = total r t f xs + total r t f (contents a) := by
  induction xs generalizing a with
  | nil => simp [total]
  | cons v xs ih =>
    rw [List.foldl_cons,ih (push_good h v),push_eq r t f h]
    simp only [total,List.map_cons,List.sum_cons]
    ring

theorem build_eq (xs : Parcels) : total r t f (build xs) = total r t f xs := by
  rw [build,fold_eq r t f start_good,show total r t f (contents {}) = 0 from rfl,add_zero]

end ClosePool.Stream
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
