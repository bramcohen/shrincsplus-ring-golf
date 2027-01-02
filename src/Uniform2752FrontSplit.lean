import Uniform2752FrontMenu
import Uniform2752FrontReach
import Uniform2752FrontTotal
import Uniform2752FrontRoute
import Uniform2752FrontMask
import Uniform2752FrontPrefix
import Uniform2752FrontSlice

namespace Uniform2752FrontSplit
open Uniform2752InteriorBandSieveUpperRef Uniform2752InteriorBandSieveExtraGroup
open Uniform2752InteriorBandSieveShortRef (capsOf)
set_option autoImplicit false

abbrev Splits := List (Nat × Nat)
def covers (L : Splits) :=
  (List.range 8).all fun h => L.any fun p => p.1.testBit h
def testSide (L : Splits) (P : Nat → Nat → Bool) :=
  L.all fun p => (List.range 8).all fun h => !(p.1.testBit h) || P h p.2

theorem split_ok (M E : Nat → Nat) (B : Nat) (L : Splits)
    (cover : covers L = true)
    (left : testSide L (fun h x => decide (M h ≤ x)) = true)
    (right : testSide L (fun h x => decide (x + E h ≤ B)) = true) :
    ((List.range 8).map fun h => M h + E h).foldl max 0 ≤ B := by
  unfold covers at cover
  unfold testSide at left right
  rw [List.all_eq_true] at cover left right
  refine (foldl_max_le _ _ _).mpr ⟨Nat.zero_le _, ?_⟩
  intro x hx
  obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hx
  obtain ⟨p, hp, bit⟩ := List.any_eq_true.mp (cover h hh)
  have lo : M h ≤ p.2 := by
    simpa [bit] using List.all_eq_true.mp (left p hp) h hh
  have hi : p.2 + E h ≤ B := by
    simpa [bit] using List.all_eq_true.mp (right p hp) h hh
  exact Nat.le_trans (Nat.add_le_add_right lo _) hi

#print axioms split_ok

def suffix (first z : Nat) (H : Nat → Nat → Nat) (h : Nat) :=
  ((List.range 3).map fun f => if first ≤ f then H h (7*f+z) else 0).sum

theorem split_sieve (q r first z B : Nat) (K : Nat → Nat) (M E : Nat → Nat)
    (hf : first < 3) (hz : z < 7)
    (fee : ∀ h < 8, suffix first z (HRef q r (capsOf q K)) h ≤ M h + E h)
    (bound : ((List.range 8).map fun h => M h + E h).foldl max 0 ≤ B) :
    ((sieveRef q r K).getD first []).getD z 0 ≤ B := by
  unfold sieveRef
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hf,
    List.getElem?_range hz, Option.map_some, Option.getD_some, CUT]
  refine (foldl_max_le _ _ _).mpr ⟨Nat.zero_le _, ?_⟩
  intro x hx
  obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hx
  exact Nat.le_trans (fee h (List.mem_range.mp hh))
    (((foldl_max_le _ _ _).mp bound).2 _ (List.mem_map.mpr ⟨h, hh, rfl⟩))

#print axioms split_sieve
end Uniform2752FrontSplit
