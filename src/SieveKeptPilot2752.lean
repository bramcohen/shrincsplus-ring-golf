import Uniform2752InteriorBandSieveShortData

namespace SieveKeptPilot2752
open Uniform2752InteriorBandSieveRef Uniform2752InteriorBandSieveShortRef
open Uniform2752InteriorBandSieveChains Uniform2752InteriorBandSieveShortData

set_option maxRecDepth 100000
set_option Elab.async false
set_option maxHeartbeats 0

def accept (A : List Arc) (l a : Nat) (p : List Nat) :=
  decide (a + gapA A (hiOfA A l) p ≤ MAXG)

def kept (A : List Arc) : Nat → Nat → Nat → Bool → Nat → List (List Nat)
  | 0, l, _, _, a => if accept A l a [] then [[]] else []
  | d+1, l, p, z, a =>
    (if accept A l a [] then [[]] else []) ++
    scan A (fun j =>
      if okA A l p z j = true then
        (kept A d (j+1) (childPrior1A A l) (z || ageA A j == 0)
          (a + (loA A j - hiOfA A l))).map (j :: ·)
      else []) (hiOfA A l + (MAXG-a)) (NA-l) l

theorem filterScan (A : List Arc) (g : Nat → List (List Nat))
    (P : List Nat → Bool) (lim f j : Nat) :
    (scan A g lim f j).filter P = scan A (fun i => (g i).filter P) lim f j := by
  induction f generalizing j with
  | zero => rfl
  | succ f ih =>
    simp only [scan]
    split
    · rw [List.filter_append, ih]
    · rfl

theorem acceptStep (A : List Arc) (l a j : Nat) :
    (fun p => accept A l a (j :: p)) =
      accept A (j+1) (a + (loA A j - hiOfA A l)) := by
  funext p
  simp only [accept, gapA, Nat.add_assoc, hiOfA, Nat.succ_ne_zero, if_false,
    Nat.add_sub_cancel] <;> rfl

theorem keptEq (A : List Arc) (d l p : Nat) (z : Bool) (a : Nat) :
    (chainsA A d l p z a).filter (accept A l a) = kept A d l p z a := by
  induction d generalizing l p z a with
  | zero =>
    simp only [chainsA, List.filter_cons, List.filter_nil, kept]
  | succ d ih =>
    rw [chainsA, List.filter_cons, filterScan, kept]
    have step (j : Nat) :
        ((if okA A l p z j = true then
          (chainsA A d (j+1) (childPrior1A A l) (z || ageA A j == 0)
            (a + (loA A j - hiOfA A l))).map (j :: ·)
          else []).filter (accept A l a)) =
        (if okA A l p z j = true then
          (kept A d (j+1) (childPrior1A A l) (z || ageA A j == 0)
            (a + (loA A j - hiOfA A l))).map (j :: ·)
          else []) := by
      split
      · rw [filter_map_cons, acceptStep, ih]
      · rfl
    simp only [step]
    split <;> rfl

def first (A : List Arc) (j : Nat) :=
  if loA A j ≤ hiOfA A 0 + (MAXG - 0) then
    if okA A 0 0 false j = true then
      (kept A 4 (j+1) (childPrior1A A 0) (false || ageA A j == 0)
        (0 + (loA A j - hiOfA A 0))).map (j :: ·)
    else []
  else []

theorem firstEq (A : List Arc) (j : Nat) : chunkA A j = first A j := by
  have h : (fun p => decide (gapA A 0 p ≤ MAXG)) = accept A 0 0 := by
    funext p
    simp [accept, hiOfA]
  rw [chunkA, h, first]
  split
  · split
    · rw [filter_map_cons, acceptStep, keptEq]
    · rfl
  · rfl

theorem c5 : chunkA arcsL 5 = sl5 := by
  rw [firstEq]
  decide +kernel

#print axioms filterScan
#print axioms acceptStep
#print axioms keptEq
#print axioms firstEq
#print axioms c5

end SieveKeptPilot2752
