import Uniform2752Certificate2752
import SourceLowBridge2752
import SourceLowLoad06_2752
import SourceLowLoad10_2752
import SourceLowLoad20_2752

/-! The full-table probe of CertificateInputs2752. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Joint2752
set_option autoImplicit false

theorem certificate_final_rows : finalCertificate = true := by
  apply finalCertificate_of_rows
  intro t
  by_cases h : t.val < 10
  · exact finalRow_loads_00_09 t h
  by_cases k : t.val < 20
  · exact finalRow_loads_10_19 t ⟨Nat.le_of_not_lt h, k⟩
  exact finalRow_loads_20_27 t (Nat.le_of_not_lt k)

#print axioms certificate_final_rows
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Joint2752

namespace Uniform2752Certificate2752
open Alias29.U2752 ShrincsGolf
open Short2755.Primary.RootGame.Alias29.Reentry
open Short2755.Primary.RootGame.Alias29.External.Strong2754P
open Ordinary2754.Triple.Repair.Lag.Physical
open Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Joint2752
open scoped BigOperators
set_option maxRecDepth 24000
set_option maxHeartbeats 3500000

/-- The two retained bounds share one checked row certificate. -/
theorem certificate_of_final_rows
    -- CERT.3.2.ASM
    (price : ∀ sk : SecretKey, (𝔼 m, images2752.signPrice sk m) ≤ (2 : ℝ) ^ 16)
    -- R.1–14
    (reader : ∀ (a : ShrincsGolf.Adversary images2752.sizes) (Q : ℕ),
      380724 ≤ Q → Q - 2 ≤ 2^127 → Nonempty (ReaderCharge.Log.ReaderInputs a Q))
    -- L.3.ASM
    (joint : 2^20 * totalCost exactRows ≤ 2530580843)
    -- CERT.8.2.ASM
    (walk : ∀ h x, LogCap.Reserve.WalkAtTop h x) :
    ShrincsGolf.Certificate images2752 502029 :=
  images2752_certificate price reader (low_rows_of_final certificate_final_rows)
    (low_terminal_of_final certificate_final_rows) joint walk

#print axioms certificate_of_final_rows
end Uniform2752Certificate2752
