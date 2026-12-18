import Uniform2754ImagesFeedStep
namespace Uniform2754.Calls.Stream
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Shp
variable {V : Type} (r : V → V → Bool)
def feed (get : ℕ → Option V) : ℕ → ℕ → ℕ → Buffer V → Option (ℕ × List (V × V))
  | 0,s,_,_ => some (s,[])
  | k+1,s,t,b =>
    if t = 0 then some (s,[]) else do
      let x ← get s
      let c := push b s x
      let a := newp r c.left c.right s
      let z ← feed get k (s+1) (t-a.length) c
      return (z.1,a.take t ++ z.2)

theorem feed_ok (l u : List V) (e : l.length = u.length) (k s t : ℕ)
    (h : s+k ≤ l.length+u.length) :
    feed r (pull l u) k s t (loaded l u s) = some (readPairs r l u k s t) := by
  induction k generalizing s t with
  | zero => rfl
  | succ k ih =>
    rw [feed,readPairs]
    split
    · rfl
    · obtain ⟨v,d,p⟩ := pull_ok l u s e (by omega)
      have a : newp r (loaded l u (s+1)).left (loaded l u (s+1)).right s = newp r l u s :=
        prefixStep _ _ _ _ _ _ le_rfl le_rfl
      have q := ih (s+1) (t-(newp r l u s).length) (by omega)
      simp [d,p,a,q]
#print axioms feed_ok
end Uniform2754.Calls.Stream
