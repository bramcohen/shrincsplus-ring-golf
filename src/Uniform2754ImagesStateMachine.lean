import Uniform2754ImagesSupplyWalk
import Uniform2754ImagesStateBoth
import Uniform2754ImagesStateSource
namespace Uniform2754.Calls.Stream
structure Machine (V : Type) where
  State : Type
  start : State
  next : State → Option (V × State)

variable {V W : Type}
def realizes (M : Machine V) (xs : List V) :=
  ∃ P : Provides M.next (fun i => xs[i]?), P.atIndex M.start 0

def weave (l u : Machine V) : Machine V :=
  ⟨ℕ × l.State × u.State,(0,l.start,u.start),alternate l.next u.next⟩
theorem woven {l u : Machine V} {xs ys : List V} (a : realizes l xs) (b : realizes u ys) :
    ∃ P : Provides (weave l u).next (pull xs ys), P.atIndex (weave l u).start 0 := by
  obtain ⟨p,h⟩ := a
  obtain ⟨q,t⟩ := b
  exact ⟨both p q,rfl,h,t⟩

def mapFeed (r : V → V → Bool) (f : V × V → W) (n : ℕ) (m : Machine V) : Machine W :=
  ⟨Cursor V × m.State,(startCursor n,m.start),emitOne r m.next f⟩

theorem mapFeed_ok (r : V → V → Bool) (f : V × V → W) (n : ℕ) (m : Machine V)
    {get : ℕ → Option V} (P : Provides m.next get) (h : P.atIndex m.start 0)
    (xs : List (V × V)) (e : supplies r get (startCursor n) xs) :
    realizes (mapFeed r f n m) (xs.map f) := by
  refine ⟨produce r m.next f P (startCursor n) xs e,?_,h⟩
  exact noReads r get _
#print axioms mapFeed_ok
end Uniform2754.Calls.Stream
