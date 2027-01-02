import HeavyCloseCollect2752
import Std.Data.TreeMap.Lemmas

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace ClosePool.Stream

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

#print axioms here
#print axioms away
#print axioms start_good
#print axioms merge_ne
end ClosePool.Stream
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
