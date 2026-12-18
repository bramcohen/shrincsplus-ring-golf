import Uniform2754ChainActiveShape
namespace Uniform2754.ChainActive
open Finset Short2755.Primary.RootGame.Alias29
open Reentry ChainBins Paired.ChainHistory Group
open scoped Classical
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 18000

def lane (i m : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => if i=0 then 0 else Lanes.nextLane i j m

variable {J : Type} [Fintype J] [DecidableEq J]
def rank {b : ℕ} (r : J → Run) (z : J → Fin (Paths.radix b)) : ℕ → ℕ
  | 0 => if retained r then 0 else Frame.outcome b r z * 2048
  | j+1 => if retained r then bin (Paths.radix b) (Frame.outcome b r z) j else 0

omit [DecidableEq J] in
theorem bounded {b : ℕ} (r : J → Run) (z : J → Fin (Paths.radix b)) :
    Frame.outcome b r z ≤ Paths.radix b := by
  unfold Frame.outcome Contacts.admitted
  exact (card_le_univ _).trans_eq (Fintype.card_fin _)

theorem rankRow {b : ℕ} (r : J → Run) (z : J → Fin (Paths.radix b))
    (i : ℕ) (V : ℕ → ℚ) :
    row b r z i V = (∑ j ∈ range 13, (rank (b:=b) r z j:ℚ)*V (lane i (arrivals r) j)) /
      ((Paths.radix b:ℚ)*2048) := by
  rw [←blockEq b r z i V (bounded (b:=b) r z),show 13=12+1 by rfl,sum_range_succ']
  by_cases h : retained r
  · simp [block,keepEq,h,rank,lane,coeff,sum_div,div_mul_eq_mul_div]
  rw [block]
  simp only [keepEq,if_neg h,sub_zero,one_mul,zero_mul,add_zero,rank,lane,Nat.cast_zero,sum_const_zero,zero_add]
  rw [←sum_mul,total b r z (bounded (b:=b) r z)]
  push_cast
  rw [mul_right_comm,div_mul_eq_mul_div,mul_div_mul_right _ _ (by norm_num)]

variable {H : Type} [Fintype H] [DecidableEq H] {u b : ℕ} {s : H → Kind} {P : Finset H}

def denom (b n m : ℕ) : ℕ :=
  2048 * Paths.radix b ^ (n+m+1) * 16^n * 32768^m

def mass (k : Pick u b s P) (sw sh : Bool) (d : Fin 4) :=
  ∏ j : ↥P, unitCost sw sh d (s j.val) (emit k j)

def columns (k : Pick u b s P) (sw sh : Bool) (d : Fin 4) (j : ℕ) :=
  ∑ z : ↥P → Fin (Paths.radix b), mass k sw sh d * rank (b:=b) (runs k) z j

theorem perRoute (k : Pick u b s P) (sw sh : Bool) (d : Fin 4) (i : ℕ) (V : ℕ → ℚ)
    {n m : ℕ} (hn : centers s P = n) (hm : P.card=n+m) :
    (∏ j : ↥P, localCost sw sh d (s j.val) (emit k j)) *
      ((∑ z, row b (runs k) z i V) / (Paths.radix b:ℚ)^P.card) =
      (∑ j ∈ range 13, (columns k sw sh d j:ℚ)*V (lane i m j)) / denom b n m := by
  rw [productCost k sw sh d hn hm,hm]
  simp_rw [rankRow (b:=b) (runs k) _ i V,(pattern k hn hm).1,←sum_div]
  rw [sum_comm]
  unfold columns denom mass
  simp only [Nat.cast_sum,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,pow_succ,←mul_sum,←sum_mul]
  simp only [mul_assoc,←mul_sum]
  ring

#print axioms perRoute
end
end Uniform2754.ChainActive
