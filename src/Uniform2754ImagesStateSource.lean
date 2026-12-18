import Uniform2754ImagesStatePull
import Uniform2754ImagesStateOne
namespace Uniform2754.Calls.Stream
variable {V S W : Type} (r : V → V → Bool)
variable (next : S → Option (V × S)) (f : V × V → W)

def emitOne (z : Cursor V × S) : Option (W × Cursor V × S) := do
  let d := z.1
  let (([x],c),s) ← drive r next d.fuel d.position 1 d.buffer d.pending z.2 | none
  return (f x,c,s)

variable {get : ℕ → Option V} (P : Provides next get) (d : Cursor V) (xs : List (V × V))
def produce (e : supplies r get d xs) : Provides (emitOne r next f) (fun i => (xs.map f)[i]?) where
  atIndex z i :=
    resumeCursor r get d i = some (xs.take i,z.1) ∧ P.atIndex z.2 z.1.position
  step := by
    rintro ⟨c,s⟩ i v ⟨h,b⟩ q
    rw [List.getElem?_map] at q
    cases k : xs[i]? with
    | none => simp [k] at q
    | some x =>
      rw [k,Option.map_some] at q
      obtain ⟨y,a,u⟩ := advanceOne r get d c xs i x k h e
      obtain ⟨z,m,j⟩ := drive_ok r next get P c.fuel c.position 1 c.buffer c.pending s ([x],y) b a
      exact ⟨(y,z),by simp [emitOne,m,Option.some.inj q],u,j⟩
#print axioms produce
end Uniform2754.Calls.Stream
