import HeavyStreamKeys2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace ClosePool.Stream

variable (r : Row) (t : ℕ) (f : State → ℚ)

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

#print axioms at_cons
#print axioms absent
#print axioms present
end ClosePool.Stream
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
