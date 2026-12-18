import Alias29FlatBill
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Paths _root_.Alias29 _root_.Alias29.Radix
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 17000
def bins (b s m k a c i : ℕ) (j : Fin 12) :=
  Integer.field (Integer.grid (Integer.shape b) s m k a c) (i*12+j.val)
def gain (b s k a c i : ℕ) (j : Fin 12) :=
  bins b s 2 k a c i j - bins b s 0 k a c i j
theorem legalStarts {u : ℕ} (hu : Width u) (b : ℕ) :
    Integer.legalSlot (Integer.shape b) (starts u b) := by
  rcases hu with rfl|rfl|rfl <;> unfold Integer.legalSlot Integer.shape starts <;>
    split_ifs <;> omega
theorem binsOrder (b s k a c i : ℕ) (j : Fin 12)
    (hs : Integer.legalSlot (Integer.shape b) s) (hb : Integer.blocked s a c=false)
    (hk : k≠0) (ht : k+a+c≤6) (hi : i≤k+a+c) :
    bins b s 0 k a c i j ≤ bins b s 2 k a c i j ∧
    (i=k+a+c → bins b s 0 k a c i j = bins b s 2 k a c i j) := by
  have h := hs
  unfold Integer.legalSlot at h
  exact Integer.gridOrder _ (by omega : Integer.shape b < 9) _ (by omega : s<5) hs
    k (by omega) hk a (by omega) c (by omega) hb i hi j.val j.isLt
theorem binsMass (b s k a c i : ℕ) :
    Integer.mass (Integer.shape b) s k a c i = ∑ j, bins b s 2 k a c i j := by
  rw [Integer.mass,Integer.summed,←Fin.sum_univ_eq_sum_range]
  rfl
theorem tableRows (b s m k a c : ℕ) (hs : s ≤ 4) (hm : m=0 ∨ m=2) (f : ℕ → Fin 12 → ℚ) :
    Frame.tableCost b s m k a c f =
      ∑ i ∈ range (k+a+c+1), ∑ j, (bins b s m k a c i j:ℚ) * f i j := by
  rw [Frame.tableCost,Frame.gridSum,sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [bins,asField,←gridCorrect _ _ _ _ _ _ hs hm,add_comm j.val,mul_comm 12]
  rfl
#print axioms binsOrder
#print axioms tableRows
end
end Short2755.Primary.RootGame.Alias29.Reentry
