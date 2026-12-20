import Uniform2754IncompleteWaveBlockNames
import Uniform2754IncompleteWaveChain
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 2700
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
namespace AnyCut
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
namespace EarlyCut
open _root_.Uniform2754.IncompleteBlockFold

theorem entryFactor {I J k y : ℕ} (hk : k ≤ I) (hy : y ≤ J) (z : ℚ≥0) :
    (I.choose k : ℚ≥0) * ((J.choose y : ℚ≥0) * (orders (entryState I J (k,y)) * z)) =
      (I.factorial : ℚ≥0) * J.factorial * ((k.factorial : ℚ≥0)⁻¹ * z) := by
  have pos : (k.factorial : ℚ≥0) ≠ 0 := by positivity
  simp only [orders,entryState]
  conv_rhs => rw [←chooseOrder hk,←chooseOrder hy]
  field_simp

theorem entryLe (B : ℕ) (I J : Finset (Fin n)) (small : I.card + J.card ≤ 28)
    (P : Finset (Fin n) → Finset (Fin n) → ℚ≥0)
    (le : ∀ K ⊆ I, ∀ C ⊆ J, P K C ≤
      orders (entryState I.card J.card (K.card,C.card)) *
        shortFold B (entryState I.card J.card (K.card,C.card))) :
    ∑ K ∈ I.powerset, ∑ C ∈ J.powerset, P K C ≤ bill B I.card J.card := by
  refine le_trans ?_ (shortBillLe B _ _ small)
  unfold shortBill slice
  rw [sum_powerset,mul_sum]
  refine sum_le_sum fun k hk => ?_
  simp_rw [sum_powerset (s := J)]
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun y hy => ?_
  rw [←entryFactor (Nat.le_of_lt_succ (mem_range.mp hk)) (Nat.le_of_lt_succ (mem_range.mp hy)),
    ←card_powersetCard,←card_powersetCard,←nsmul_eq_mul,←sum_const]
  refine sum_le_sum fun K hK => ?_
  rw [←nsmul_eq_mul,←sum_const]
  refine sum_le_sum fun C hC => ?_
  obtain ⟨sub,rfl⟩ := mem_powersetCard.mp hK
  obtain ⟨sub',rfl⟩ := mem_powersetCard.mp hC
  exact le K sub C sub'

#print axioms entryLe
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
