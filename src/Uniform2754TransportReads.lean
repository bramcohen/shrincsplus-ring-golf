import Uniform2754TransportReduced
namespace Uniform2754.Menu.Transport
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000
variable {K I S : Type} [DecidableEq K]

theorem lookup_key (key : I → K) (i : I) (xs : List I) :
    key ((lookup key i xs).getD i) = key i := by
  induction xs with
  | nil => rfl
  | cons j xs ih =>
    by_cases e : key i = key j
    · simp [lookup,e]
    · simp [lookup,e,ih]

theorem lookup_mem (key : I → K) (i : I) (xs : List I) :
    (lookup key i xs).isSome = true ↔ key i ∈ xs.map key := by
  induction xs with
  | nil => simp [lookup]
  | cons j xs ih =>
    by_cases e : key i = key j <;> simp [lookup,e,ih]

variable (c : Control I S) (key : I → K) (mask : I → Label → Option Label)

def fetch : Reduced K (S × List I) where
  next st := (c.next st.1).map key
  advance st ans := match c.next st.1 with
    | none => st
    | some i =>
      let old := lookup key i st.2
      (c.advance st.1 i old (mask (old.getD i) ans),
       if old.isSome then st.2 else st.2 ++ [i])

def visibleAt (a : K → Answer) (i : I) := mask i (label (a (key i)))
def keysOf (key : I → K) (xs : List I) := (xs.map key).toFinset

theorem keys_step (i : I) (xs : List I) :
    keysOf key (if (lookup key i xs).isSome then xs else xs ++ [i]) =
      insert (key i) (keysOf key xs) := by
  split
  · exact (insert_eq_of_mem (List.mem_toFinset.mpr ((lookup_mem key i xs).mp (by assumption)))).symm
  · ext k
    simp [keysOf]

theorem first_reads (a : K → Answer) (n : ℕ) (s : S) (xs : List I) :
    keysOf key (run c key (visibleAt key mask a) n s xs).2 =
      keysOf key xs ∪ (fetch c key mask).used a n (s,xs) := by
  unfold Reduced.used
  induction n generalizing s xs with
  | zero => simp [run,Reduced.log]
  | succ n ih =>
    cases h : c.next s with
    | none => simp [run,Reduced.log,fetch,h]
    | some i =>
      rw [run,Reduced.log]
      simp only [fetch,h,Option.map_some,visibleAt,lookup_key]
      specialize ih (c.advance s i (lookup key i xs)
        (mask ((lookup key i xs).getD i) (label (a (key i)))))
        (if (lookup key i xs).isSome then xs else xs ++ [i])
      simp only [fetch,keys_step] at ih
      rw [ih]
      ext k
      simp [or_left_comm]

theorem once (showAt : I → Option Label) (n : ℕ) (s : S) (xs : List I)
    (h : (xs.map key).Nodup) :
    ((run c key showAt n s xs).2.map key).Nodup := by
  induction n generalizing s xs with
  | zero => exact h
  | succ n ih =>
    rw [run]
    cases c.next s with
    | none => exact h
    | some i =>
      apply ih
      split
      · exact h
      · rw [List.map_append,List.nodup_append_comm]
        simpa using And.intro (mt (lookup_mem key i xs).mpr (by assumption)) h

theorem memo_probability [Fintype K] (a : K → Answer) (n : ℕ) (s : S) :
    (((fetch c key mask).histories a n (s,[])).card : ℚ) / Fintype.card (K → Answer) =
      ∏ k ∈ keysOf key (run c key (visibleAt key mask a) n s []).2,
        mass (label (a k)) := by
  rw [first_reads,show keysOf key [] = ∅ by simp [keysOf],empty_union]
  exact Reduced.probability (fetch c key mask) a n (s,[])

#print axioms once
#print axioms memo_probability
#print axioms first_reads
end
end Uniform2754.Menu.Transport
