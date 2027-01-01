import HeavyStreamValue2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace ClosePool.Stream

variable (r : Row) (t : ℕ) (f : State → ℚ)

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

#print axioms push_eq
#print axioms fold_eq
#print axioms build_eq
end ClosePool.Stream
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
