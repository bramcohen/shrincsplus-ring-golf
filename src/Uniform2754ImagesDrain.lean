import Uniform2754ImagesFeed
namespace Uniform2754.Calls.Stream
open ShrincsGolfCandidate.Match
variable {V : Type}
structure Cursor (V : Type) where
  fuel : ℕ
  position : ℕ
  buffer : Buffer V
  pending : List (V × V)
variable (r : V → V → Bool) (get : ℕ → Option V)

def drain : ℕ → ℕ → ℕ → Buffer V → List (V × V) →
    Option (List (V × V) × Cursor V)
  | k,s,t,b,a => if t ≤ a.length then
      some (a.take t, ⟨k,s,b,a.drop t⟩)
    else match k with
      | 0 => some (a,⟨0,s,b,[]⟩)
      | k+1 => do
        let v ← get s
        let c := push b s v
        let more := newp r c.left c.right s
        let z ← drain k (s+1) (t-a.length) c more
        return (a ++ z.1,z.2)

def resumeCursor (d : Cursor V) (t : ℕ) :=
  drain r get d.fuel d.position t d.buffer d.pending

def startCursor (cap : ℕ) : Cursor V := ⟨cap+cap,0,⟨[],[]⟩,[]⟩

theorem savedOnly (d : Cursor V) (t : ℕ) (e : t ≤ d.pending.length) :
    resumeCursor r get d t = some (d.pending.take t,{d with pending := d.pending.drop t}) := by
  cases d with
  | mk k s b a =>
    change t ≤ a.length at e
    cases k <;> simp [resumeCursor,drain,e]
#print axioms savedOnly
end Uniform2754.Calls.Stream
