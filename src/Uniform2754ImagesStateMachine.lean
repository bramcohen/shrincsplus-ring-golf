import Uniform2754ImagesSupplyWalk
import Uniform2754ImagesStatePull
import Uniform2754ImagesSupply
namespace Uniform2754.Calls.Stream
section
section
variable {V : Type} (r : V → V → Bool) (get : ℕ → Option V)
theorem advanceOne (d c : Cursor V) (xs : List (V × V))
    (i : ℕ) (x : V × V) (q : xs[i]? = some x)
    (h : resumeCursor r get d i = some (xs.take i,c)) (e : supplies r get d xs) :
    ∃ y,resumeCursor r get c 1 = some ([x],y) ∧
      resumeCursor r get d (i+1) = some (xs.take (i+1),y) := by
  obtain ⟨hi,hx⟩ := List.getElem?_eq_some_iff.mp q
  obtain ⟨y,a⟩ := e (i+1) hi
  refine ⟨y,?_,a⟩
  rw [resumeCursor] at h
  rw [resumeCursor,drainMore,h,Option.bind_some,finishMore,
    List.take_succ_eq_append_getElem hi,hx] at a
  cases z : resumeCursor r get c 1 with
  | none => rw [z] at a;contradiction
  | some w =>
    rw [z,Option.map_some] at a
    have k := Option.some.inj a
    have l : xs.take i ++ w.1 = xs.take i ++ [x] := congrArg Prod.fst k
    have b := congrArg Prod.snd k
    exact congrArg some (Prod.ext (List.append_cancel_left l) b)
#print axioms advanceOne
end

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
end

section
variable {V S T : Type}
def alternate (l : S → Option (V × S)) (u : T → Option (V × T)) (d : ℕ × S × T) :=
  if d.1 % 2 = 0 then (l d.2.1).map (fun z => (z.1,d.1+1,z.2,d.2.2))
  else (u d.2.2).map (fun z => (z.1,d.1+1,d.2.1,z.2))

def both {xs ys : List V} {l : S → Option (V × S)} {u : T → Option (V × T)}
    (a : Provides l (fun i => xs[i]?)) (b : Provides u (fun i => ys[i]?)) :
    Provides (alternate l u) (pull xs ys) where
  atIndex d i := d.1 = i ∧ a.atIndex d.2.1 ((i+1)/2) ∧ b.atIndex d.2.2 (i/2)
  step := by
    rintro ⟨j,s,t⟩ i v ⟨g,h,k⟩ e
    change j = i at g
    subst j
    unfold pull at e
    split at e
    · rename_i p
      rw [show (i+1)/2 = i/2 by omega] at h
      obtain ⟨y,d,z⟩ := a.step s _ v h e
      refine ⟨(i+1,y,t),by simp [alternate,p,d],rfl,?_,?_⟩
      · rwa [show (i+1+1)/2 = i/2+1 by omega]
      · rwa [show (i+1)/2 = i/2 by omega]
    · rename_i p
      obtain ⟨y,d,z⟩ := b.step t _ v k e
      refine ⟨(i+1,s,y),by simp [alternate,p,d],rfl,?_,?_⟩
      · rwa [show (i+1+1)/2 = (i+1)/2 by omega]
      · rwa [show (i+1)/2 = i/2+1 by omega]
#print axioms both
end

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
