import Alias29JoinedPrices
import Uniform2754MarginDefs
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedHigh
open Contacts Finset Batch Paired Paired.RapidRank _root_.Alias29.PairLite
noncomputable section
set_option maxHeartbeats 16000000
set_option maxRecDepth 65000
set_option exponentiation.threshold 65536

/-- The high charge includes direct hits and uses the same cut as the old plan. -/
def scaled (f : RawRates) : RawRates := fun k n => scale * f k n
theorem scaleBill (f : RawRates) :
    largeBill (during (scaled f)) = scale * largeBill (during f) := by
  unfold largeBill
  rw [mul_sum]
  apply sum_congr rfl
  intro k _
  rw [mul_left_comm]
  congr 1
  unfold Load.unscaled
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  simp only [during,scaled]
  split_ifs <;> ring

def oldTarget : RawRates := fun k n => Capped.targetPrice k (tierAt k n)
theorem oldNumbers :
    84325768/10^6 ≤ scale * largeBill (during oldTarget) * 10^6 ∧
    scale * largeBill (during oldTarget) * 10^6 ≤ 84325769/10^6 := by
  decide +kernel

def Endpoints := ∀ k q, q ∈ JoinedPrices.endpoints k → Capped.Checked k q true
theorem original (h : Endpoints) :
    largeBill (during (scaled bothRate)) * 10^6 ≤ 84325769/10^6 := by
  have hs : 0 ≤ scale := by decide +kernel
  have he : largeBill (during bothRate) ≤ largeBill (during oldTarget) := by
    apply largeMonotone
    intro k q l _
    unfold during
    split
    · rename_i u
      obtain ⟨a,_,c⟩ := tiers k q l u
      exact (tier k q a).trans (Capped.bound k _ true (h k _ (JoinedPrices.member k _ c)))
    exact le_rfl
  rw [scaleBill]
  exact le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he hs) (by positivity)) oldNumbers.2

theorem fixed (h : Endpoints) :
    largeBill (during (scaled bothRate)) ≤ 86/10^6 := by
  linarith only [original h]

theorem fromLedger (h : JoinedPrices.Remaining) :
    largeBill (during (scaled bothRate)) ≤ 85/10^6 := by
  linarith only [original h.peaks]

#print axioms original
#print axioms fixed
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedHigh
