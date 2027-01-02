import Uniform2754TransportStopped
namespace Uniform2754.Menu.Transport
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000
section
structure Reduced (K S : Type) where
  next : S → Option K
  advance : S → Label → S

namespace Reduced
variable {K S : Type} [DecidableEq K] (c : Reduced K S)
def log (a : K → Answer) : ℕ → S → List (K × Label)
  | 0,_ => []
  | n+1,s => match c.next s with
    | none => []
    | some k => (k,label (a k)) :: log a n (c.advance s (label (a k)))

def used (a : K → Answer) (n : ℕ) (s : S) := ((c.log a n s).map Prod.fst).toFinset

theorem replay (a b : K → Answer) (n : ℕ) (s : S) :
    c.log a n s = c.log b n s ↔ ∀ k ∈ c.used a n s, label (a k) = label (b k) := by
  unfold used
  induction n generalizing s with
  | zero => simp [log]
  | succ n ih =>
    cases h : c.next s with
    | none => simp [log,h]
    | some k =>
      by_cases e : label (a k) = label (b k)
      · simp [log,h,← e,ih]
      · simp [log,h,e]

variable [Fintype K]
def histories (a : K → Answer) (n : ℕ) (s : S) :=
  univ.filter (fun b : K → Answer => c.log a n s = c.log b n s)

theorem probability (a : K → Answer) (n : ℕ) (s : S) :
    ((c.histories a n s).card : ℚ) / Fintype.card (K → Answer) =
      ∏ k ∈ c.used a n s, mass (label (a k)) := by
  have e : c.histories a n s = Fintype.piFinset
      (fun k => if k ∈ c.used a n s then fiber (label (a k)) else (univ : Finset Answer)) := by
    ext b
    simp only [histories,mem_filter,mem_univ,true_and,replay,Fintype.mem_piFinset]
    constructor
    · intro h k
      split
      · exact mem_filter.mpr ⟨mem_univ _,(h k (by assumption)).symm⟩
      · exact mem_univ _
    · intro h k hk
      simpa [hk,fiber,eq_comm] using h k
  rw [e,Fintype.card_piFinset,Nat.cast_prod,Fintype.card_fun,Nat.cast_pow]
  rw [show (Fintype.card Answer : ℚ) ^ Fintype.card K =
    ∏ _k : K, (Fintype.card Answer : ℚ) by rw [prod_const,card_univ],←prod_div_distrib]
  rw [← prod_sdiff (subset_univ (c.used a n s))]
  rw [prod_eq_one (s:=univ \ c.used a n s) (by
    intro k hk
    simp [(mem_sdiff.mp hk).2,Answer]),one_mul]
  apply prod_congr rfl
  intro k hk
  simp only [if_pos hk,mass,Answer,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat]

#print axioms probability
end Reduced
end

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
