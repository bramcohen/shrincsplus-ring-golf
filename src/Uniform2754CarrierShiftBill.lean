import Uniform2754CarrierShiftFiber
import Uniform2754CarrierShiftSum

/-! Combine physical source groups into a bound for a complete load slice.
The cover counts only sources of load at most the requested output load. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.ShiftFiber
open Finset _root_.Uniform2754.CarrierPacked
noncomputable section
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 512
variable {n : ℕ}

def count (A : Part n → Finset Census) (p : Census) (ps : List (Part n)) :=
  (ps.map fun u => if p ∈ A u then (1:ℚ) else 0).sum

theorem split_groups (S : Step) (Z : Finset Census) (T : Table)
    (A : Part n → Finset Census) (ps : List (Part n)) (sub : ∀ u ∈ ps, A u ⊆ S.source) :
    (ps.map fun u => bill S (A u) Z T).sum =
      ∑ p ∈ S.source, count A p ps *
        (T p * ∑ z ∈ Z, entry S p z / (z.centers.factorial : ℚ)) := by
  induction ps with
  | nil => simp [count]
  | cons u ps ih =>
    rw [List.map_cons,List.sum_cons,ih (fun v hv => sub v (by simp [hv]))]
    have h : S.source.filter (fun p => p ∈ A u) = A u := by
      ext p
      simp only [mem_filter]
      exact ⟨And.right,fun m => ⟨sub u (by simp) m,m⟩⟩
    simp only [count,List.map_cons,List.sum_cons,add_mul,sum_add_distrib,ite_mul,one_mul,zero_mul]
    rw [← sum_filter,h]
    rfl

theorem projected_bill (S : Step) (Z : Finset Census) (T : Table) (q : ℕ)
    (A : Part n → Finset Census) (ps : List (Part n)) (sub : ∀ u ∈ ps, A u ⊆ S.source)
    (cover : ∀ p ∈ S.source, count A p ps = if p.load ≤ q then 1 else 0)
    (slice : ∀ z, z ∈ Z ↔ z.load=q) :
    (∑ z ∈ Z, Rolling.roll S T z / (z.centers.factorial : ℚ)) =
      (ps.map fun u => bill S (A u) Z T).sum := by
  rw [split_groups S Z T A ps sub]
  simp only [Rolling.roll,div_eq_mul_inv,sum_mul,mul_assoc]
  rw [sum_comm]
  refine sum_congr rfl fun p hp => ?_
  rw [cover p hp]
  split
  · rw [one_mul,mul_sum]
  · rename_i h
    rw [zero_mul]
    refine sum_eq_zero fun z hz => ?_
    rw [entryZero S hp z (by rw [(slice z).mp hz]; omega),zero_mul,mul_zero]


theorem piece (S : Step) (A Z : Finset Census) (T : Table) (u : Part n) (q : ℕ)
    (hi : u.i ≤ q) (slice : ∀ z, z ∈ Z ↔ z.load=q) (sub : A ⊆ S.source)
    (shape : ∀ p ∈ A, p.centers=u.i ∧ p.load ≤ q ∧ p.b+p.c+p.d ≤ u.N)
    (price : ℕ → ℕ → ℚ)
    (same : ∀ p ∈ A, ∀ t d, menuPrice S.last (S.menu p) p.centers t d = price t d)
    (a b : ℕ → ℚ) (ab : ∀ t ≤ u.N, a t * b t = (u.scale : ℚ)/2^384)
    (left : ∀ t ≤ u.N, ∀ h ≤ q-u.i,
      0 ≤ mass A T u.i t h ∧ mass A T u.i t h ≤ ((u.P.coeff t).coeff h : ℚ) * a t)
    (right : ∀ t ≤ u.N, ∀ d ≤ q-u.i, mass A T u.i t (q-u.i-d) ≠ 0 →
      0 ≤ price t d ∧ price t d ≤ ((u.V.coeff (u.N-t)).coeff d : ℚ) * b t) :
    bill S A Z T ≤ (u.cost q : ℚ) / 2^384 := by
  have hz : ∀ z, z ∈ Z ↔ z.load=u.i+(q-u.i) := by simpa [Nat.add_sub_of_le hi] using slice
  rw [factor S A Z T u.i (q-u.i) u.N hz (fun _ h => sub h)
    (by simpa only [Nat.add_sub_of_le hi] using shape) price same]
  rw [Part.cost,if_pos hi,Nat.cast_mul,mul_div_assoc]
  exact bounded A T u.i (q-u.i) u.N price u.P u.V a b _ (by
    exact div_nonneg (Nat.cast_nonneg _) (by norm_num)) ab left right

theorem paid (S : Step) (Z : Finset Census) (T : Table) (q : ℕ)
    (A : Part n → Finset Census) (ps : List (Part n)) (sub : ∀ u ∈ ps, A u ⊆ S.source)
    (cover : ∀ p ∈ S.source, count A p ps = if p.load ≤ q then 1 else 0)
    (slice : ∀ z, z ∈ Z ↔ z.load=q)
    (localBound : ∀ u ∈ ps, bill S (A u) Z T ≤ (u.cost q : ℚ) / 2^384)
    (v : List ℕ) (checked : (ps.map fun u => u.cost q).sum ≤ v[q]?.getD 0 * 2^277) :
    (∑ z ∈ Z, Rolling.roll S T z / (z.centers.factorial : ℚ)) ≤
      (v[q]?.getD 0 : ℕ) / (2:ℚ)^107 := by
  rw [projected_bill S Z T q A ps sub cover slice]
  have h (xs : List (Part n)) (hs : ∀ u ∈ xs, u ∈ ps) :
      (xs.map fun u => bill S (A u) Z T).sum ≤ ((xs.map fun u => u.cost q).sum : ℕ) / (2:ℚ)^384 := by
    induction xs with
    | nil => simp
    | cons u xs ih =>
      simp only [List.map_cons,List.sum_cons,Nat.cast_add,add_div]
      exact add_le_add (localBound u (hs u (by simp))) (ih (fun v hv => hs v (by simp [hv])))
  refine (h ps (fun _ hu => hu)).trans ?_
  have c := Nat.cast_le (α := ℚ) |>.mpr checked
  refine (div_le_div_of_nonneg_right c (by norm_num : (0:ℚ) ≤ 2^384)).trans ?_
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  apply le_of_eq
  ring

#print axioms paid
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.ShiftFiber
