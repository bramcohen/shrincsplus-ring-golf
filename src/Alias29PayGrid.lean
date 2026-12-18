import Alias29ContactsGrouped
import Alias29MarkValue
import Alias29Fallback
namespace Short2755.Primary.RootGame.Alias29.Reentry.Frame
open Finset Paths _root_.Alias29.Radix _root_.Alias29
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 16000
theorem byDegree {S : Type} [Fintype S] (w n : S → ℕ) (f : ℕ → ℚ) (r : ℕ) (h : ∀ z, n z ≤ r) :
    (∑ z, (w z:ℚ) * f (n z)) = ∑ i ∈ range (r+1), (atDegree w n i:ℚ) * f i := by
  have all : ∀ z ∈ univ, n z ∈ range (r+1) := fun z _ => mem_range.mpr (Nat.lt_succ_of_le (h z))
  rw [← sum_fiberwise_of_maps_to all]
  apply sum_congr rfl
  intro i _
  rw [atDegree,Nat.cast_sum,sum_mul]
  exact sum_congr rfl fun z hz => by rw [(mem_filter.mp hz).2]

def gridPay (b : ℕ) (f : ℕ → Fin 12 → ℚ) : Reward :=
  fun i n _ => ∑ j : Fin 12, (bin (radix b) n j:ℚ) * f i j
def slotPay (d : ℕ) (f : ℕ → ℚ) : Reward :=
  fun i n flags => if flags d then n * f i else 0
def grossPay (f : ℕ → ℚ) : Reward := fun i _ _ => f i
def gridSum (v r : ℕ) (f : ℕ → Fin 12 → ℚ) :=
  ∑ j : Fin 12, ∑ i ∈ range (r+1), (unpack Paths.base v (j.val+12*i):ℚ) * f i j
def columnSum (B v r : ℕ) (f : ℕ → ℚ) :=
  ∑ i ∈ range (r+1), (unpack B v i:ℚ) * f i

variable {H : Type} [Fintype H] [DecidableEq H]
variable (b s m k a c : ℕ) (e : H ≃ Groups k a c)
local notation "L" => (fun j => profiles s m k a c (e j))
local notation "A" => (fun j => profiles s 2 k a c (e j))
theorem numStay (hs : s ≤ 4) (hm : m ≤ 2) (z : Assignment b L) :
    continuing b L z ≤ k+a+c := by
  refine le_trans (b:=∑ _ : H, 1) ?_ ?_
  · exact sum_le_sum fun j _ => properProfiles s m k a c hs hm (e j) _ (List.get_mem _ _)
  simp only [sum_const,card_univ,Fintype.card_congr e,Groups,Fintype.card_sum,
    Fintype.card_fin,smul_eq_mul]
  omega
theorem gridTotal (hs : s ≤ 4) (hm : m=0 ∨ m=2) (ht : k+a+c ≤ 6) (f : ℕ → Fin 12 → ℚ) :
    activeBill b L (gridPay b f) =
      gridSum (FastRows.code b s m k a c).toNat (k+a+c) f := by
  simp only [activeBill,gridPay,mul_sum]
  rw [sum_comm,gridSum,code_ok _ _ _ _ _ _ hs hm]
  apply sum_congr rfl
  intro j _
  trans ∑ z, (units b L z j:ℚ) * f (continuing b L z) j
  · apply sum_congr rfl
    intro z _
    rw [units,Nat.cast_mul]
    ring
  rw [byDegree (fun z => units b L z j) (continuing b L) (fun i => f i j) (k+a+c)
    (numStay b s m k a c e hs (by omega))]
  exact sum_congr rfl fun i hi => by
    rw [decoded b s m k a c e hs hm ht i (by have := mem_range.mp hi; omega) j]
theorem slotTotal (hs : s ≤ 4) (d : ℕ) (hd : d ∈ Set.Icc 1 4) (ht : k+a+c ≤ 6) (f : ℕ → ℚ) :
    activeBill b A (slotPay d f) =
      columnSum Paths.base (FastRows.markValue b s d k a c FastRows.base).toNat (k+a+c) f := by
  trans ∑ z, (Paths.weight b A d z:ℚ) * f (continuing b A z)
  · unfold activeBill
    apply sum_congr rfl
    intro z _
    by_cases h : Paths.keep b A d z <;> simp only [slotPay,Paths.weight,h,if_true,
      if_false,Nat.cast_mul,Nat.cast_zero] <;> ring
  rw [byDegree _ _ _ (k+a+c) (numStay b s 2 k a c e hs le_rfl),columnSum]
  exact sum_congr rfl fun i hi => by
    rw [markDecoded b s d k a c e hs hd ht i (by have := mem_range.mp hi; omega)]
theorem grossTotal (hs : s ≤ 4) (ht : k+a+c ≤ 28) (f : ℕ → ℚ) :
    activeBill b A (grossPay f) =
      columnSum largeBase (overflow b s k a c largeBase) (k+a+c) f := by
  simp only [activeBill,grossPay]
  rw [byDegree _ _ _ (k+a+c) (numStay b s 2 k a c e hs le_rfl),columnSum]
  exact sum_congr rfl fun i hi => by
    rw [looseAt b s k a c e hs ht i (by have := mem_range.mp hi; omega)]
#print axioms gridTotal
#print axioms slotTotal
#print axioms grossTotal
end
end Short2755.Primary.RootGame.Alias29.Reentry.Frame
