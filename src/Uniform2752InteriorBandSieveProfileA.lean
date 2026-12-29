import Uniform2752InteriorBandSieveImagesFast
import Uniform2752InteriorBandSieveComplete

/-!
`colOf`, `feeOf`, `profile` and `deleteRef` reading the arcs from a list, as in
`Uniform2752InteriorBandSieveChains`, with the word-parallel images. At
`arcs` they are the reference forms (`colOf_eq`, `profile_eq`, `delete_eq`);
the kernel evaluates them at the literal `arcsL`.
-/

namespace Uniform2752InteriorBandSieveProfileA
open Uniform2752InteriorBandSieveRef Uniform2752InteriorBandSieveBinsRef Uniform2752InteriorBandSieveShortRef
open Uniform2752InteriorBandSieveChains Uniform2752InteriorBandSieveImagesFast

section
variable (A : List Arc)

def intervalsA : Nat → List Nat → List (Nat × Nat)
  | v, [] => if v < width then [(v, width)] else []
  | v, j :: p => (if v < loA A j then [(v, loA A j)] else []) ++ intervalsA (hiA A j) p

def lastHiA : Nat → List Nat → Nat
  | v, [] => v
  | _, j :: p => lastHiA (hiA A j) p

def firstAge1A : List Nat → Nat
  | [] => 0
  | j :: _ => if loA A j = 0 then ageA A j + 1 else 0

def lastAge1A (p : List Nat) : Nat :=
  match p.getLast? with
  | none => 0
  | some j => if lastHiA A 0 p = width then ageA A j + 1 else 0

def leastA (p : List Nat) : Nat := p.foldl (fun m j => min m (ageA A j)) 2

def colOfA (p : List Nat) : Nat := 7 * leastA A p + lastAge1A A p

def feeOfA (p : List Nat) : Nat := fee (firstAge1A A p) (lastAge1A A p)

def profileA (p : List Nat) : Profile :=
  (p.length, gapA A 0 p, eta (firstAge1A A p) (lastAge1A A p), imagesFast (intervalsA A 0 p))

def canDelA (p : List Nat) : List Nat :=
  p.filter fun j => decide (0 < loA A j) && decide (hiA A j < width) && decide (3 ≤ ageA A j)

def deleteA (p : List Nat) : List (List Nat × List Nat × Nat) :=
  (subs (canDelA A p)).map fun chosen =>
    (p.filter fun j => !chosen.contains j, sortNat (chosen.map (ageA A)), mult (chosen.map (ageA A)))

end

theorem intervals_eq : ∀ (v : Nat) (p : List Nat), intervals v p = intervalsA arcs v p
  | _, [] => rfl
  | v, j :: p => by simp only [intervals, intervalsA, intervals_eq (hi j) p]; rfl

theorem lastHi_eq : ∀ (v : Nat) (p : List Nat), lastHi v p = lastHiA arcs v p
  | _, [] => rfl
  | _, j :: p => by simp only [lastHi, lastHiA, lastHi_eq (hi j) p]; rfl

theorem colOf_eq (p : List Nat) : colOf p = colOfA arcs p := by
  unfold colOf colOfA lastAge1 lastAge1A
  rw [lastHi_eq]
  rfl

theorem feeOf_eq (p : List Nat) : feeOf p = feeOfA arcs p := by
  unfold feeOf feeOfA lastAge1 lastAge1A
  rw [lastHi_eq]
  rfl

theorem profile_eq (p : List Nat) : profile p = profileA arcs p := by
  unfold profile profileA lastAge1 lastAge1A
  rw [lastHi_eq, gapOf, gap_eq, intervals_eq, images_fast]
  rfl

theorem delete_eq (p : List Nat) : deleteRef p = deleteA arcs p := rfl

end Uniform2752InteriorBandSieveProfileA
