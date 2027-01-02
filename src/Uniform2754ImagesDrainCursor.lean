import Uniform2754ImagesDrainProgress
import Uniform2754ImagesDrain
namespace Uniform2754.Calls.Stream
open ShrincsGolfCandidate.Match
section
variable {V : Type} (r : V → V → Bool) (get : ℕ → Option V)

def observe (z : List (V × V) × Cursor V) := (z.2.position,z.1)

theorem feedZero (k s : ℕ) (b : Buffer V) :
    feed r get k s 0 b = some (s,[]) := by
  cases k <;> simp [feed]

theorem drainValue (k s t : ℕ) (b : Buffer V) (a : List (V × V)) :
    (drain r get k s t b a).map observe =
      (feed r get k s (t-a.length) b).map (fun z => (z.1,a.take t ++ z.2)) := by
  induction k generalizing s t a b with
  | zero =>
    rw [drain,feed]
    split
    · simp [observe]
    · rename_i h
      simp [observe,List.take_of_length_le (Nat.le_of_not_ge h)]
  | succ k ih =>
    rw [drain]
    split
    · rename_i h
      rw [Nat.sub_eq_zero_of_le h,feedZero]
      simp [observe]
    · rename_i h
      have ht : t-a.length ≠ 0 := by omega
      rw [feed,if_neg ht,List.take_of_length_le (Nat.le_of_not_ge h)]
      cases e : get s with
      | none => rfl
      | some v =>
        let c := push b s v
        let m := newp r c.left c.right s
        have q := ih (s+1) (t-a.length) c m
        cases ed : drain r get k (s+1) (t-a.length) c m <;>
          cases ef : feed r get k (s+1) (t-a.length-m.length) c <;>
          rw [ed,ef] at q <;> simp only [Option.map_none,Option.map_some,observe] at q
        all_goals unfold m c at ed ef
        all_goals simp only [Option.bind_eq_bind,Option.bind_some,Option.pure_def,ed,ef]
        all_goals simp_all [observe,m,c]
#print axioms drainValue
end

section
variable {V : Type} (r : V → V → Bool) (get : ℕ → Option V)
abbrev Reply (V : Type) := List (V × V) × Cursor V
def prepend (a : List (V × V)) (z : Reply V) : Reply V := (a ++ z.1,z.2)

theorem overflow (k s t : ℕ) (b : Buffer V) (a : List (V × V)) (e : a.length < t) :
    drain r get k s t b a = (drain r get k s (t-a.length) b []).map (prepend a) := by
  have q : ¬t-a.length ≤ 0 := by omega
  cases k with
  | zero => simp [drain,Nat.not_le.mpr e,q,prepend]
  | succ k =>
    cases d : get s with
    | none => simp [drain,Nat.not_le.mpr e,q,d]
    | some v =>
      let c := push b s v
      cases z : drain r get k (s+1) (t-a.length) c (newp r c.left c.right s) <;>
        simp [drain,Nat.not_le.mpr e,q,d,show push b s v = c from rfl,z,prepend]

theorem splitSaved (k s t u : ℕ) (b : Buffer V) (a : List (V × V)) (e : t ≤ a.length) :
    drain r get k s (t+u) b a =
      (drain r get k s u b (a.drop t)).map (prepend (a.take t)) := by
  by_cases h : t+u ≤ a.length
  · have h' : u ≤ (a.drop t).length := by rw [List.length_drop];omega
    have z : a.take t ++ (a.drop t).take u = a.take (t+u) := by
      rw [List.take_drop]
      simpa only [List.take_take,min_eq_left (Nat.le_add_right t u)] using
        List.take_append_drop t (a.take (t+u))
    cases k <;> simp only [drain,if_pos h,if_pos h',Option.map_some,prepend,z,List.drop_drop]
  · have h' : (a.drop t).length < u := by rw [List.length_drop];omega
    rw [overflow r get k s _ b a (by omega),overflow r get k s _ b _ h',
      List.length_drop,show u-(a.length-t) = t+u-a.length by omega]
    simp [prepend,Function.comp_def,←List.append_assoc]
    rfl
#print axioms splitSaved
end

section
variable {V : Type} (r : V → V → Bool) (get : ℕ → Option V)

def finishMore (u : ℕ) (z : Reply V) :=
  (resumeCursor r get z.2 u).map (prepend z.1)

theorem drainMore (k s t u : ℕ) (b : Buffer V) (a : List (V × V)) :
    drain r get k s (t+u) b a = (drain r get k s t b a).bind (finishMore r get u) := by
  induction k generalizing s t b a with
  | zero =>
    by_cases h : t ≤ a.length
    · rw [splitSaved r get _ _ _ _ _ _ h]
      have z := savedOnly r get (⟨0,s,b,a⟩ : Cursor V) t h
      unfold resumeCursor at z
      rw [z]
      rfl
    · have f : ¬t+u ≤ a.length := by omega
      simp [drain,h,f,finishMore,resumeCursor,prepend]
  | succ k ih =>
    by_cases h : t ≤ a.length
    · rw [splitSaved r get _ _ _ _ _ _ h]
      have z := savedOnly r get (⟨k+1,s,b,a⟩ : Cursor V) t h
      unfold resumeCursor at z
      rw [z]
      rfl
    · have f : ¬t+u ≤ a.length := by omega
      rw [drain,if_neg f,drain,if_neg h]
      cases e : get s with
      | none => rfl
      | some v =>
        let c := push b s v
        let m := newp r c.left c.right s
        have q := ih (s+1) (t-a.length) c m
        rw [show t+u-a.length = t-a.length+u by omega]
        simp only [Option.bind_eq_bind,Option.bind_some,Option.pure_def]
        rw [q]
        cases d : drain r get k (s+1) (t-a.length) c m with
        | none => rfl
        | some z =>
          cases y : resumeCursor r get z.2 u <;> simp [finishMore,y,prepend,List.append_assoc]
#print axioms drainMore
end

section
variable {V : Type} (r : V → V → Bool) (get : ℕ → Option V)

def batches : List ℕ → Cursor V → Option (Reply V)
  | [],d => some ([],d)
  | t::ts,d => (resumeCursor r get d t).bind fun z =>
      (batches ts z.2).map (prepend z.1)

theorem allBatches (ts : List ℕ) (d : Cursor V) :
    batches r get ts d = resumeCursor r get d ts.sum := by
  induction ts generalizing d with
  | nil =>
    rw [List.sum_nil,savedOnly _ _ _ _ (Nat.zero_le _)]
    simp [batches]
  | cons t ts ih =>
    rw [batches,List.sum_cons,resumeCursor,resumeCursor,drainMore]
    simp only [ih]
    rfl

theorem observeBatches (ts : List ℕ) (n : ℕ) :
    (batches r get ts (startCursor n)).map observe =
      feed r get (n+n) 0 ts.sum ⟨[],[]⟩ := by
  rw [allBatches,resumeCursor,drainValue]
  simp [startCursor]
#print axioms allBatches
#print axioms observeBatches
end

variable {V : Type} (r : V → V → Bool) (get : ℕ → Option V)
theorem resumeProgress (d : Cursor V) (ts : List ℕ) (z : Reply V)
    (h : batches r get ts d = some z) :
    d.position ≤ z.2.position ∧ z.2.position + z.2.fuel = d.position + d.fuel ∧
      ∀ i, d.position ≤ i → i < z.2.position → (get i).isSome := by
  rw [allBatches] at h
  exact progress r get _ _ _ _ _ _ h

theorem resumeFull (d : Cursor V) (ts us : List ℕ) (z w : Reply V)
    (a : batches r get ts d = some z) (b : batches r get us z.2 = some w) :
    batches r get (ts ++ us) d = some (z.1 ++ w.1,w.2) ∧
      d.position ≤ z.2.position ∧ z.2.position ≤ w.2.position ∧
      (z.2.position-d.position)+(w.2.position-z.2.position) = w.2.position-d.position := by
  have e := (resumeProgress r get d ts z a).1
  have f := (resumeProgress r get z.2 us w b).1
  refine ⟨?_,e,f,by omega⟩
  rw [allBatches,resumeCursor] at a
  rw [allBatches] at b
  rw [allBatches,List.sum_append,resumeCursor,drainMore,a,Option.bind_some,finishMore,b]
  rfl
#print axioms resumeFull
end Uniform2754.Calls.Stream
