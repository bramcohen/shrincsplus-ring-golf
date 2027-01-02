import Uniform2752RetainedFrontMenuBridge

/-! Column and suffix sums shared by both front-sieve checkers. -/

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.S1b
open Uniform2752InteriorBandSieveBinsRef (FAR NEAR)
open Uniform2752InteriorBandSieveShortRef (MAXM)
open Uniform2752InteriorBandSieveUpperRef (T ceildiv)
open Uniform2752FrontMenu (Row)
open Uniform2752RetainedFrontMenuBridge (totalVec)
set_option autoImplicit false

namespace CheckFront

def cellVecsQ (q r : Nat) (colMenus : List (List Row)) : List (List Nat) :=
  (List.range (MAXM + 1)).map fun m => totalVec q r m (colMenus.getD m [])

def extraColVecQ (q r : Nat) (colMenus : List (List Row)) : List Nat :=
  let vecs := cellVecsQ q r colMenus
  (List.range 8).map fun h =>
    ((List.range (MAXM + 1)).map fun m =>
      ceildiv (if m ≤ h then (vecs.getD m []).getD (h - m) 0 else 0)
        (FAR * NEAR * T ^ m)).sum

def extraMatQ (q r : Nat) (tab : List (List (List Row))) : List (List Nat) :=
  (List.range 21).map fun col => extraColVecQ q r (tab.getD col [])

def extraSuffixAtQ (em : List (List Nat)) (first z h : Nat) : Nat :=
  ((List.range 3).map fun f =>
    if first ≤ f then (em.getD (7 * f + z) []).getD h 0 else 0).sum

theorem range3_ite_addQ (first : Nat) (A B : Nat → Nat) :
    ((List.range 3).map fun f => if first ≤ f then A f + B f else 0).sum =
      ((List.range 3).map fun f => if first ≤ f then A f else 0).sum +
      ((List.range 3).map fun f => if first ≤ f then B f else 0).sum := by
  have hr : List.range 3 = [0, 1, 2] := rfl
  rw [hr]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  by_cases h0 : first ≤ 0 <;> by_cases h1 : first ≤ 1 <;> by_cases h2 : first ≤ 2 <;>
    simp [h0, h1, h2] <;> omega

end CheckFront

end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.S1b
