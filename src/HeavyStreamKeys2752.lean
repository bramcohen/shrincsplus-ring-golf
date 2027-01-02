import HeavyCloseCollect2752
import Std.Data.TreeMap.Lemmas

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false

namespace ClosePool.Stream

set_option maxHeartbeats 1300000

section
structure Store where
  keys : List ℕ := []
  data : Std.TreeMap ℕ Parcels := ∅

def key (s : State) :=
  (((s.center*256+s.count)*2+s.pending.toNat)*16+s.flags)*8+s.group

def lookup (a : Store) (i : ℕ) := a.data.getD i []

def push (a : Store) (v : Parcel) : Store :=
  let i := key v.1
  let l := lookup a i
  ⟨if l.isEmpty then i :: a.keys else a.keys,a.data.insert i (merge l v)⟩

theorem here (a : Store) (v : Parcel) :
    lookup (push a v) (key v.1) = merge (lookup a (key v.1)) v := by
  simp [lookup,push]

theorem away (a : Store) (v : Parcel) (i : ℕ) (ne : i ≠ key v.1) :
    lookup (push a v) i = lookup a i := by
  have h : compare (key v.1) i ≠ .eq :=
    fun e => ne (Std.LawfulEqOrd.eq_of_compare e).symm
  simp [lookup,push,Std.TreeMap.getD_insert,h]

def Good (a : Store) := a.keys.Nodup ∧ ∀ i, i ∈ a.keys ↔ lookup a i ≠ []

theorem start_good : Good {} := by
  simp [Good,lookup,Std.TreeMap.getD_emptyc]

theorem merge_ne (l : Parcels) (v : Parcel) : merge l v ≠ [] := by
  cases l with
  | nil => simp [merge]
  | cons u l =>
    unfold merge
    split <;> simp
end

variable {a : Store} (h : Good a) (v : Parcel)
include h

theorem keys_eq : (push a v).keys =
    if key v.1 ∈ a.keys then a.keys else key v.1 :: a.keys := by
  by_cases e : key v.1 ∈ a.keys
  · have ne := (h.2 _).mp e
    cases l : lookup a (key v.1) with
    | nil => exact False.elim (ne l)
    | cons p ps => simp [push,l,e]
  have l : lookup a (key v.1) = [] := by
    by_contra n
    exact e ((h.2 _).mpr n)
  simp [push,l,e]

theorem push_good : Good (push a v) := by
  constructor
  · rw [keys_eq h v]
    split
    · exact h.1
    · rename_i e
      exact List.nodup_cons.mpr ⟨e,h.1⟩
  intro i
  rw [keys_eq h v]
  by_cases ne : i = key v.1
  · subst i
    rw [here]
    split <;> rename_i e <;> simp [e,merge_ne]
  rw [away a v i ne,← h.2]
  split <;> simp [ne]

theorem fold_good (l : Parcels) : Good (l.foldl push a) := by
  induction l generalizing a with
  | nil => exact h
  | cons p l ih => exact ih (push_good h p)

end ClosePool.Stream
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
