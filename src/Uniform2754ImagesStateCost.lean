import Uniform2754ImagesStatePairs
import Uniform2754ImagesStateIndexed
namespace Uniform2754.Calls.Stream
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Shp
variable {V W : Type}
def priced (M : Machine V) (xs : List V) (actual : M.State → ℕ) (charge : ℕ → ℕ) :=
  ∃ P : Provides M.next (fun i => xs[i]?), P.atIndex M.start 0 ∧
    ∀ s i, P.atIndex s i → i ≤ xs.length → actual s = charge i

theorem initCost (M : Machine V) (xs : List V) (h : realizes M xs) :
    priced M xs (fun _ => 0) (fun _ => 0) := by
  obtain ⟨p,e⟩ := h
  exact ⟨p,e,fun _ _ _ _ => rfl⟩

def pairedCost (r : V → V → Bool) (f : V × V → W) (n w : ℕ) (l u : Machine V)
    (a : l.State → ℕ) (b : u.State → ℕ) (z : (mapFeed r f n (weave l u)).State) :=
  w*z.1.position + a z.2.2.1 + b z.2.2.2

theorem positionAt (r : V → V → Bool) (l u : List V) (cap i : ℕ)
    (hl : l.length = cap) (hu : u.length = cap) (z : Reply V)
    (e : resumeCursor r (pull l u) (startCursor cap) i = some z) :
    z.2.position = scan r l u (cap+cap) 0 i ∧ z.2.position ≤ cap+cap := by
  have a := observeBatches r (pull l u) [i] cap
  rw [allBatches,List.sum_singleton,e,Option.map_some] at a
  have q := feed_ok r l u (hl.trans hu.symm) (cap+cap) 0 i (by omega)
  rw [show loaded l u 0 = ⟨[],[]⟩ by simp [loaded]] at q
  have y := congrArg Prod.fst (Option.some.inj (a.trans q))
  have b := (progress r (pull l u) (cap+cap) 0 i ⟨[],[]⟩ [] z e).2.1
  exact ⟨y.trans (readCount ..),by omega⟩
#print axioms positionAt
end Uniform2754.Calls.Stream
