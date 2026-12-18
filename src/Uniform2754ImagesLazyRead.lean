import Uniform2754CallsScan
namespace Uniform2754.Calls.Stream
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Shp
variable {V : Type} (r : V → V → Bool) (l u : List V)

def readPairs : ℕ → ℕ → ℕ → ℕ × List (V × V)
  | 0,s,_ => (s,[])
  | k+1,s,t =>
    if t = 0 then (s,[]) else
    let a := newp r l u s
    let z := readPairs k (s+1) (t-a.length)
    (z.1,a.take t ++ z.2)

theorem readCount (k s t : ℕ) :
    (readPairs r l u k s t).1 = scan r l u k s t := by
  induction k generalizing s t with
  | zero => rfl
  | succ k ih => rw [readPairs,scan]; split <;> simp only [ih]

theorem readList (k s t : ℕ) :
    disc r l u s ++ (readPairs r l u k s t).2 =
      (disc r l u (s+k)).take ((disc r l u s).length + t) := by
  induction k generalizing s t with
  | zero => simp [readPairs,List.take_of_length_le]
  | succ k ih =>
    rw [readPairs]
    split
    · rename_i h
      obtain ⟨a,e⟩ := disc_prefix r l u (show s ≤ s+(k+1) by omega)
      rw [← e,h]
      simp
    · let a := newp r l u s
      have eq : s+(k+1) = s+1+k := by omega
      rw [eq]
      change disc r l u s ++ (a.take t ++ _) = _
      by_cases h : a.length ≤ t
      · rw [List.take_of_length_le h,← List.append_assoc]
        change disc r l u (s+1) ++ (readPairs r l u k (s+1) (t-a.length)).2 = _
        rw [ih,show disc r l u (s+1) = disc r l u s ++ a from rfl,List.length_append]
        congr 1
        omega
      · have zero : ∀ n j, (readPairs r l u n j 0).2 = [] := by
          intro n j
          cases n <;> simp [readPairs]
        rw [show t-a.length = 0 by omega,zero,List.append_nil]
        obtain ⟨v,e⟩ := disc_prefix r l u (show s+1 ≤ s+1+k by omega)
        have le : (disc r l u s).length + t ≤ (disc r l u (s+1)).length := by
          rw [disc,List.length_append]
          exact Nat.add_le_add_left (Nat.le_of_not_ge h) _
        rw [←e,List.take_append_of_le_length le,show disc r l u (s+1) = disc r l u s ++ a from rfl,List.take_append]
        simp [a]
theorem exactRead (t : ℕ) :
    readPairs r l u (l.length+u.length) 0 t =
      (tauH r l u t, (disc r l u (l.length+u.length)).take t) := by
  apply Prod.ext
  · exact (readCount r l u _ _ t).trans (scan_eq r l u t)
  · simpa [disc] using readList r l u (l.length+u.length) 0 t
#print axioms exactRead
end Uniform2754.Calls.Stream
