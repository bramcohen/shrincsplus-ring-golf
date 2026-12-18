import Uniform2754ImagesDrain
namespace Uniform2754.Calls.Stream
open ShrincsGolfCandidate.Match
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
end Uniform2754.Calls.Stream
