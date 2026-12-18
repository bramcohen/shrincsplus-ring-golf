import Uniform2754ImagesDrain
namespace Uniform2754.Calls.Stream
open ShrincsGolfCandidate.Match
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
end Uniform2754.Calls.Stream
