import Uniform2754CarrierFifthGroups

/-! Sum the charged group products and spend the reserved 33/32
factor on the physical prices, keeping the original target scale. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.Fifth
open Finset ShiftFiber _root_.Uniform2754.CarrierPacked
noncomputable section
open scoped Classical
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 512
variable {n : ℕ}

def amount (S : Step) (T : Table) (Z : Finset Census) (q : ℕ) (s : Segment n) :=
  bill S (s.sources S q) Z T

theorem projected (S : Step) (T : Table) (Z : Finset Census) (q : ℕ)
    (ss : List (Segment n)) (ok : ss.map key = keys n) (hq : q < n)
    (slice : ∀ z, z ∈ Z ↔ z.load=q) :
    (∑ z ∈ Z, Rolling.roll S T z / (z.centers.factorial : ℚ)) =
      (ss.map (amount S T Z q)).sum := by
  have split (xs : List (Segment n)) :
      (xs.map (amount S T Z q)).sum =
        ∑ p ∈ S.source, (xs.map fun s => if p ∈ s.sources S q then (1:ℚ) else 0).sum *
          (T p * ∑ z ∈ Z, entry S p z / (z.centers.factorial : ℚ)) := by
    induction xs with
    | nil => simp
    | cons s xs ih =>
      rw [List.map_cons,List.sum_cons,ih]
      have eq : S.source.filter (fun p => p ∈ s.sources S q) = s.sources S q := by
        ext p
        simp [Segment.sources]
      simp only [List.map_cons,List.sum_cons,add_mul,sum_add_distrib,ite_mul,one_mul,zero_mul]
      rw [← sum_filter,eq]
      rfl
  rw [split]
  simp only [Rolling.roll,div_eq_mul_inv,sum_mul,mul_assoc]
  rw [sum_comm]
  refine sum_congr rfl fun p hp => ?_
  rw [counts ss ok S q hq p hp]
  split
  · rw [one_mul,mul_sum]
  · rename_i h
    rw [zero_mul]
    refine sum_eq_zero fun z hz => ?_
    rw [entryZero S hp z (by rw [(slice z).mp hz]; omega),zero_mul,mul_zero]

theorem paid (S : Step) (T : Table) (Z : Finset Census) (q : ℕ) (ss : List (Segment n))
    (ok : ss.map key = keys n) (hq : q < n) (slice : ∀ z, z ∈ Z ↔ z.load=q)
    (nn : good T) (ready : ∀ s ∈ ss, s.Ready)
    (inp : ∀ s ∈ ss, s.Incoming T) (pay : ∀ s ∈ ss, s.Covered S T)
    (v : List ℕ) (checked : 33 * (ss.map fun s => s.part.cost q).sum ≤ 32 * (v[q]?.getD 0 * 2^277)) :
    (∑ z ∈ Z, Rolling.roll S T z / (z.centers.factorial : ℚ)) ≤
      (v[q]?.getD 0 : ℕ) / (2:ℚ)^107 := by
  rw [projected S T Z q ss ok hq slice]
  have h (xs : List (Segment n)) (sub : ∀ x ∈ xs, x ∈ ss) :
      (xs.map (amount S T Z q)).sum ≤
        ((xs.map fun s => s.part.cost q).sum : ℕ) * (33/32 : ℚ) / 2^384 := by
    induction xs with
    | nil => simp
    | cons s xs ih =>
      have hs := sub s (by simp)
      simp only [List.map_cons,List.sum_cons,Nat.cast_add,add_mul,add_div]
      exact add_le_add (s.piece S Z T q hq slice nn (ready s hs) (inp s hs) (pay s hs))
        (ih fun x hx => sub x (by simp [hx]))
  refine (h ss (fun _ hm => hm)).trans ?_
  have c := Nat.cast_le (α := ℚ) |>.mpr checked
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at c
  refine le_trans ?_ ((div_le_div_of_nonneg_right c (by positivity : (0:ℚ) ≤ 32 * 2^384)).trans_eq ?_)
  · exact le_of_eq (by ring)
  · ring

#print axioms paid
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.Fifth
