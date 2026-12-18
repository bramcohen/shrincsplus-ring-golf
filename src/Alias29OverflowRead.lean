import Alias29BareGrid
namespace Short2755.Primary.RootGame.Alias29.Paths
open Finset _root_.Alias29 _root_.Alias29.Radix
open scoped Classical
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 18000
variable (b s k a c : ℕ)
local notation "P" => profiles s 2 k a c
theorem bareRead (hs : s ≤ 4) (ht : k+a+c ≤ 28) (R : ℕ) (hR : 128^28 < R)
    (i : ℕ) (hi : i ≤ 28) :
    unpack R (rawFull s k a c R) i = atDegree (bareWeight P) (bareStay P) i := by
  rw [←bareFull]
  refine recover _ _ _ 29 ?_ ((bareBound s k a c hs ht).trans_lt hR) _ (Nat.lt_succ_of_le hi)
  intro x
  apply Nat.lt_succ_of_le
  refine le_trans (b:=∑ _ : Groups k a c, 1) ?_ (by simp [Groups];omega)
  exact sum_le_sum fun j _ => properProfiles s 2 k a c hs le_rfl j _ (List.get_mem _ _)
theorem overflowRead (hs : s ≤ 4) (ht : k+a+c ≤ 28) (i : ℕ) (hi : i ≤ 28) :
    unpack largeBase (overflow b s k a c largeBase) i =
      radix b^(k+a+c)*((Integer.full s k a c >>> (256*i)) % 2^256) := by
  rw [←smallFull _ _ _ _ hs,Nat.shiftRight_eq_div_pow,pow_mul,←Radix.field,
      largeFull,scaleAt,bareRead _ _ _ _ hs ht largeBase (by decide) i hi,
      bareRead _ _ _ _ hs ht (2^256) (by decide) i hi]
  intro j hj
  rw [bareRead _ _ _ _ hs ht _ (by decide) j (hj.trans hi)]
  have h : atDegree (bareWeight P) (bareStay P) j ≤ 128^28 :=
    le_trans (sum_le_sum_of_subset (filter_subset _ _)) (bareBound _ _ _ _ hs ht)
  have r : radix b^(k+a+c) ≤ 2048^28 :=
    (Nat.pow_le_pow_left (limits b).2 _).trans (Nat.pow_le_pow_right (by decide) ht)
  exact (Nat.mul_le_mul r h).trans_lt (by decide +kernel)
#print axioms overflowRead
end
end Short2755.Primary.RootGame.Alias29.Paths
