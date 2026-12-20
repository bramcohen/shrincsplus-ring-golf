import Uniform2754HighSourceOrderedEventOrdEarlyLabels

/-! A finite computation of the retained tree addresses. Coordinates
are residues in 0 through 2048. A branch is retained if it reaches a
window site before it encounters a root. -/
namespace Uniform2754.EarlyReplay.Skeleton

abbrev Bits := Nat → Bool

def root (b : Bits) (t : Nat) := if b (t-1) then 2 else 2047

def next (b : Bits) (t x : Nat) (d : Bool) :=
  (2*x + 2*(b t).toNat + 2049 - 2*d.toNat) % 2049

def marked (b : Bits) (t x : Nat) :=
  (11 ≤ t && t ≤ 13 && x != root b t && (t != 11 || x != 0) && (x ≤ 5 || 2045 ≤ x))

structure Seed where
  depth : Nat
  date : Nat
  child : Nat

def initial (b : Bits) : List Seed :=
  let h := 2*(b 0).toNat + (b 1).toNat
  let starts := (List.range 319).map fun i => (2049 + 2*(64*h+63) - 2*i) % 2049
  ((starts.filter fun x => x != 0 && x != root b 8).map fun x => ⟨6,8,x⟩) ++
    (List.range 5).flatMap fun j =>
      [false,true].map fun d => ⟨5-j,9+j,next b (8+j) (root b (8+j)) d⟩

def paths (b : Bits) : Nat → Nat → Nat → List (List Bool)
  | 0, _, _ => []
  | n+1, t, x =>
    if x == root b t then [] else
    let l := paths b n (t+1) (next b t x false)
    let r := paths b n (t+1) (next b t x true)
    if marked b t x || !l.isEmpty || !r.isEmpty then
      [] :: (l.map (false :: ·) ++ r.map (true :: ·))
    else []

def addresses (b : Bits) : List (Nat × List Bool) :=
  (initial b).zipIdx.flatMap fun p =>
    (paths b p.1.depth p.1.date p.1.child).map fun q => (p.2,q)

def nodes (xs : List Label) : List (Nat × List Bool) :=
  xs.filterMap fun
    | .node i p => some (i,p)
    | _ => none

def check (b : Bits) (xs : List Label) := (addresses b).all (nodes xs).contains

theorem node_mem {xs : List Label} {i : Nat} {p : List Bool} (h : (i,p) ∈ nodes xs) :
    Label.node i p ∈ xs := by
  obtain ⟨z,hz,he⟩ := List.mem_filterMap.mp h
  cases z <;> simp at he
  obtain ⟨rfl,rfl⟩ := he
  exact hz

theorem covers {xs : List Label} {b : Bits} (h : check b xs) {i : Nat} {q : Seed}
    (hi : (initial b)[i]? = some q) {p : List Bool}
    (hp : p ∈ paths b q.depth q.date q.child) : Label.node i p ∈ xs := by
  simp only [check,List.all_eq_true,List.contains_iff_mem] at h
  exact node_mem (h _ (List.mem_flatMap.mpr
    ⟨(q,i),by simpa [List.mem_zipIdx_iff_getElem?] using hi, List.mem_map.mpr ⟨p,hp,rfl⟩⟩))

#print axioms covers
end Uniform2754.EarlyReplay.Skeleton
