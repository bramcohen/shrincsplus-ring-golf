import Uniform2754HighSourceOrderedEventOrdEarlyBoundary
import Uniform2754HighSourceOrderedEventOrdEarlyFrames

/-! Each span starts after an offset from the root. Its last site
is either the next flag or the return to the root. -/
namespace Uniform2754.EarlyReplay.Skeleton

structure Span where
  start : Nat
  gap : Nat

def Span.stop (a : Span) := a.start+a.gap+1

def site (b : Bits) (t off : Nat) := (root b t + off) % 2049

def clear (b : Bits) (t : Nat) (a : Span) :=
  (List.range a.gap).all fun j => !marked b t (site b t (a.start+j+1))

def contiguous : Nat → List Span → Bool
  | off, [] => off == 2049
  | off, a::l => off == a.start && contiguous a.stop l

def stateAt (xs : List Label) (t j : Nat) (l : Table.Scope) : Option Nat → Bool
  | none => false
  | some i =>
    match xs[i]? with
    | some (.state d k) => t == d && j == k && l.contains (i,true)
    | _ => false

def isFlag (xs : List Label) (t x : Nat) (l : Table.Scope) : Option Nat → Bool
  | none => false
  | some i =>
    match xs[i]? with
    | some (.flag d y) => t == d && x == y && l.contains (i,false)
    | _ => false

def boundaryCheck (b : Bits) (xs : List Label) (t j : Nat) (a : Span) (v : Scan.Input) :=
  validScope xs v.scope && clear b t a &&
  (if j == 0 then v.first.isNone else stateAt xs t (j-1) v.scope v.first) &&
  (if j == width t then v.last.isNone && v.flag.isNone else
    stateAt xs t j v.scope v.last && isFlag xs t (site b t a.stop) v.scope v.flag)

def dayCheck (b : Bits) (xs : List Label) (t : Nat) (l : List Span) (vs : List Scan.Input) :=
  l.length == width t + 1 && vs.length == l.length && contiguous 0 l &&
  ((l.zip vs).zipIdx.all fun p => boundaryCheck b xs t p.2 p.1.1 p.1.2)

theorem at_index {b : Bits} {xs : List Label} {t : Nat} {l : List Span} {vs : List Scan.Input}
    (h : dayCheck b xs t l vs) {i : Nat} {a : Span} {v : Scan.Input}
    (ha : l[i]? = some a) (hv : vs[i]? = some v) : boundaryCheck b xs t i a v := by
  unfold dayCheck at h
  have hm : ((a,v),i) ∈ (l.zip vs).zipIdx := by
    simp only [List.mem_zipIdx_iff_getElem?]
    clear h
    induction i generalizing l vs with
    | zero => cases l <;> cases vs <;> simp_all
    | succ i ih =>
      cases l with
      | nil => simp at ha
      | cons y l =>
        cases vs with
        | nil => simp at hv
        | cons w vs => exact ih ha hv
  exact List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 _ hm

def part (r : Receipt) (t : Nat) : List Scan.Input :=
  if t == 11 then r.steps.take 9 else if t == 12 then (r.steps.drop 9).take 10
  else r.steps.drop 19

def partition (b : Bits) (xs : List Label) (ls : List (List Span)) (r : Receipt) :=
  [11,12,13].all fun t => dayCheck b xs t (ls.getD (t-11) []) (part r t)

theorem part_eq (r : Receipt) : part r 11 ++ part r 12 ++ part r 13 = r.steps := by
  have he := List.take_append_drop 10 (r.steps.drop 9)
  rw [List.drop_drop] at he
  change (r.steps.take 9 ++ (r.steps.drop 9).take 10) ++ r.steps.drop (9+10) = r.steps
  rw [List.append_assoc,he,List.take_append_drop]

theorem day_of_partition {b : Bits} {xs : List Label} {ls : List (List Span)} {r : Receipt}
    (h : partition b xs ls r) {t : Nat} (hl : 11 ≤ t) (hu : t ≤ 13) :
    dayCheck b xs t (ls.getD (t-11) []) (part r t) := by
  exact List.all_eq_true.mp h t (by simp; omega)

#print axioms at_index
end Uniform2754.EarlyReplay.Skeleton
