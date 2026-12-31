import Uniform2752InteriorBandSieveProfileA
import Mathlib.Tactic.Eval

namespace Uniform2752InteriorBandSieveSetsData
open Uniform2752InteriorBandSieveShortRef Uniform2752InteriorBandSieveChains
open Uniform2752InteriorBandSieveProfileA Uniform2752InteriorBandSieveRef
open Uniform2752InteriorBandSieveImagesFast Uniform2752InteriorBandSieveBinsRef
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

def lowMask (k : Nat) := (2^4096-1) / (2^(2^k)+1)

theorem lowMask_eq (k : Nat) (hk : k < 12) : lowMask k = maskOf k := by
  have cases12 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 := by omega
  rcases cases12 with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

def level : Nat → Nat → Nat
  | 0, x => x
  | k+1, x => lvl (2^k) (lowMask k) (level k x)

theorem level_eq (k x : Nat) (hk : k ≤ 12) : level k x = swarUp k x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [level,swarUp,lowMask_eq k (by omega),ih (by omega)]

def quickImages (ivs : List (Nat × Nat)) : List Nat :=
  (List.range 5).map fun k => level 12
    (ivs.foldl (fun z iv => z ||| block iv.1 iv.2 (k+2)) 0 % 2^2050)

theorem quick_eq : quickImages = imagesFast := by
  funext ivs
  unfold quickImages imagesFast
  apply List.map_congr_left
  intro k _
  exact level_eq 12 _ (Nat.le_refl _)

def quickProfile (A : List Arc) (p : List Nat) : Profile :=
  (p.length, gapA A 0 p, eta (firstAge1A A p) (lastAge1A A p),
    quickImages (intervalsA A 0 p))

theorem quickProfile_eq (A : List Arc) : quickProfile A = profileA A := by
  funext p
  unfold quickProfile profileA
  rw [quick_eq]

#print axioms lowMask_eq
#print axioms level_eq
#print axioms quick_eq
#print axioms quickProfile_eq

/-- Propose the ordered queues. The interleave checks use the original slices of slOf. -/
def proposeColumns (j start count : Nat) : List (List (List Nat × Profile)) :=
  let paths := ((chunkA arcsL j).drop start).take count
  (List.range 21).map fun col =>
    (paths.filter fun p => colOfA arcsL p == col).map fun p => (p, quickProfile arcsL p)

end Uniform2752InteriorBandSieveSetsData
