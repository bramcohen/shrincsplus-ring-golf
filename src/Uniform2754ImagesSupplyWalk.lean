import Uniform2754ImagesSupply
import Uniform2754CallsOffers
namespace Uniform2754.Calls.Stream
variable {V A : Type} (r : V → V → Bool) (get : ℕ → Option V)
variable (G R : A → Bool) (f : V × V → A)
def serve : ℕ → ℕ → Cursor V → Option ((ℕ × Bool) × Cursor V)
  | 0,_,d => some ((0,true),d)
  | _+1,0,d => some ((0,true),d)
  | n+1,k+1,d => do
    let ([x],c) ← resumeCursor r get d 1 | none
    if G (f x) then return ((1,false),c)
    let (out,m) ← serve n (if R (f x) then k else k+1) c
    return ((out.1+1,out.2),m)

theorem noReads (d : Cursor V) : resumeCursor r get d 0 = some ([],d) := by
  rw [savedOnly _ _ _ _ (Nat.zero_le _)]
  simp

theorem serveWalk (xs : List (V × V)) (k : ℕ) (d : Cursor V) (e : supplies r get d xs) :
    let v := walk G R f xs k
    ∃ m, serve r get G R f xs.length k d = some (v,m) ∧
      resumeCursor r get d v.1 = some (xs.take v.1,m) := by
  induction xs generalizing k d with
  | nil => exact ⟨d,rfl,noReads r get d⟩
  | cons x xs ih =>
    cases k with
    | zero => exact ⟨d,rfl,noReads r get d⟩
    | succ k =>
      obtain ⟨c,a,b⟩ := supplyNext r get e
      by_cases h : G (f x) = true
      · exact ⟨c,by simp [serve,a,walk,h],by simpa [walk,h] using a⟩
      let j := if R (f x) then k else k+1
      obtain ⟨m,s,t⟩ := ih j c b
      refine ⟨m,?_,?_⟩
      · simp only [j] at s
        simp [serve,a,walk,h,s]
      · simp only [walk,if_neg h,List.take_succ_cons]
        let i := (walk G R f xs j).1
        change resumeCursor r get d (i+1) = some (x::xs.take i,m)
        rw [resumeCursor] at a
        rw [show i+1 = 1+i by omega,resumeCursor,drainMore,a,Option.bind_some,finishMore]
        change resumeCursor r get c i = some (xs.take i,m) at t
        rw [t]
        rfl
#print axioms serveWalk
end Uniform2754.Calls.Stream
