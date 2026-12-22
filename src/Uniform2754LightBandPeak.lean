import Uniform2754LightSlicePeak

/-! UNTESTED. Decode the side and occupancy class once per band field.
Skip every k outside the class and x outside the first label range. -/
namespace Uniform2754.LightPriceDigits
open Uniform2754.LightBillFold Uniform2754.LightCountBill
open Uniform2754.LightLiveFit (maxTo le_maxTo)

variable (D R q scale : Nat) (p prev : Nat → Nat → Nat)
  (T : Nat → Nat → Counts) (K : Nat → Bool → Lanes)

private def byClass (q m : Nat) (f : Nat → Nat) :=
  if m < 2 then (if m ≤ q then f m else 0)
  else maxTo (fun j => f (j+2)) (q-1)

private theorem le_byClass (q k : Nat) (f : Nat → Nat) (hk : k ≤ q) :
    f k ≤ byClass q (min k 2) f := by
  by_cases small : k < 2
  · rw [byClass, Nat.min_eq_left (by omega : k ≤ 2), if_pos small, if_pos hk] <;> exact Nat.le_refl _
  · rw [byClass, Nat.min_eq_right (by omega : 2 ≤ k), if_neg (by decide : ¬ 2 < 2)]
    have h := le_maxTo (fun j => f (j+2)) (k-2) (q-1) (by omega)
    simpa only [show k-2+2 = k by omega] using h

def classPeak (g t : Nat) :=
  byClass q (g%3) fun k =>
    maxTo (fun x => if x < tagFloor (t/16) then 0 else
      slicePeak D R q scale k x p prev (T k x) (K k) (decide (3 ≤ g)) t) (q+1-k)

theorem classPeak_pass (k x : Nat) (h : Bool) (t : Nat)
    (lim : k+x ≤ q) (active : ¬ x < tagFloor (t/16)) :
    liveSlice D R q scale k x p prev (T k x) (K k) h t
      (classPeak D R q scale p prev T K (3*h.toNat + min k 2) t) = true := by
  apply liveSlice_of_peak
  have side : decide (3 ≤ 3*h.toNat + min k 2) = h := by
    cases h <;> simp [Bool.toNat] <;> omega
  have grp : min k 2 = (3*h.toNat + min k 2)%3 := by omega
  rw [classPeak, ← grp]
  refine Nat.le_trans ?_ (le_byClass q k _ (by omega))
  refine Nat.le_trans ?_ (le_maxTo _ x _ (by omega))
  rw [if_neg active, side]
  exact Nat.le_refl _

def bandPeak (width : Nat) (key : Nat → Nat) (n : Nat) :=
  classPeak D R q scale p prev T K (n/width) (key n)

theorem liveBand_peak (width : Nat) (key : Nat → Nat) (k x : Nat) (lim : k+x ≤ q) :
    liveBand D R q scale k x p prev (T k x) (K k) width key
      (bandPeak D R q scale p prev T K width key) = true := by
  have pass (h : Bool) (j : Nat) (hj : j < width) :
      let n := width*(3*h.toNat + min k 2)+j
      (if x < tagFloor (key n/16) then true else
        liveSlice D R q scale k x p prev (T k x) (K k) h (key n)
          (bandPeak D R q scale p prev T K width key n)) = true := by
    intro n
    split
    · rfl
    · rename_i active
      have group : n/width = 3*h.toNat + min k 2 := by
        unfold n
        rw [Nat.add_comm, Nat.add_mul_div_left _ _ (by omega : 0 < width),
          Nat.div_eq_of_lt hj, Nat.zero_add]
      rw [bandPeak, group]
      exact classPeak_pass D R q scale p prev T K k x h (key n) lim active
  simp only [liveBand, Bool.and_eq_true, List.all_eq_true, List.mem_range]
  exact ⟨pass false, pass true⟩

#print axioms liveBand_peak
end Uniform2754.LightPriceDigits
