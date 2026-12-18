import Uniform2754ImagesStatePartial
import Uniform2754ImagesStateCost
namespace Uniform2754.Calls.Stream
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Shp
variable {V : Type} (r : V → V → Bool) (l u : List V)
theorem backExact (cap i : ℕ) (hl : l.length ≤ cap) (hu : u.length ≤ cap)
    (z : Reply V) (e : resumeCursor r (pull l u) (startCursor cap) i = some z) :
    z.2.position = scan r l u (l.length+u.length) 0 i ∧
    z.1 = (disc r l u (l.length+u.length)).take i := by
  have a := observeBatches r (pull l u) [i] cap
  rw [allBatches,List.sum_singleton,e,Option.map_some] at a
  have eq := feedBack r l u (cap+cap) 0 i (l.length+u.length) (z.2.position,z.1)
    (by simp) (by simp) (by omega) (by omega) (by
      rw [show loaded l u 0 = ⟨[],[]⟩ by simp [loaded]]
      exact a.symm)
  rw [exactRead,←scan_eq] at eq
  exact Prod.mk.inj eq
#print axioms backExact
end Uniform2754.Calls.Stream
