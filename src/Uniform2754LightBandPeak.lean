import Uniform2754LightSlicePeak

/-! UNTESTED. Decode the side and occupancy class once per band field.
Skip every k outside the class and x outside the first label range. -/
namespace Uniform2754.LightPriceDigits
open Uniform2754.LightBillFold Uniform2754.LightCountBill
open Uniform2754.LightLiveFit (maxTo le_maxTo)

variable (D R q scale : Nat) (p prev : Nat → Nat → Nat)
  (T : Nat → Nat → Counts) (K : Nat → Bool → Lanes)

def classPeak (g t : Nat) :=
  maxTo (fun k =>
    if min k 2 = g%3 then
      maxTo (fun x => if x < tagFloor (t/16) then 0 else
        slicePeak D R q scale k x p prev (T k x) (K k) (decide (3 ≤ g)) t) (q+1-k)
    else 0) (q+1)

theorem classPeak_pass (k x : Nat) (h : Bool) (t : Nat)
    (lim : k+x ≤ q) (active : ¬ x < tagFloor (t/16)) :
    liveSlice D R q scale k x p prev (T k x) (K k) h t
      (classPeak D R q scale p prev T K (3*h.toNat + min k 2) t) = true := by
  apply liveSlice_of_peak
  have side : decide (3 ≤ 3*h.toNat + min k 2) = h := by
    cases h <;> simp [Bool.toNat] <;> omega
  have grp : min k 2 = (3*h.toNat + min k 2)%3 := by omega
  unfold classPeak
  refine Nat.le_trans ?_ (le_maxTo _ k _ (by omega))
  rw [if_pos grp]
  refine Nat.le_trans ?_ (le_maxTo _ x _ (by omega))
  rw [if_neg active, side]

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
