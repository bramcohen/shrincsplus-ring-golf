import Uniform2754LightBandPeak
import Uniform2754LightAdvanceFixed

/-! UNTESTED. The root reads the fitted 16-slot table directly.
Only the ticket calculation needs the eight additional fields per group. -/
namespace Uniform2754.LightPriceDigits
open Uniform2754.LightCountBill

variable (u q : Nat) (base : Nat → Nat → Nat → Nat) (prev : Nat → Nat → Nat)
  (T : Nat → Nat → Nat → Counts) (K : Nat → Nat → Bool → Lanes)

def fitSlots :=
  bandPeak (denFixed u 2) (16*radixFixed 2) q (1000*advanceFixed u 2 q 1)
    (base 5) prev (T 2) (K 2) 16 (fun n => 4*(n%16))

def fitExtra :=
  bandPeak (denFixed u 2) (16*radixFixed 2) q (1000*advanceFixed u 2 q 1)
    (base 5) prev (T 2) (K 2) 8 (fun n => 16*(n/2%4)+4*(n%2)+1)

def fitRootInput (g j : Nat) :=
  if j < 4 then base 5 g j else fitSlots u q base prev T K (16*g+(j-4)/4)

def fitHits :=
  bandPeak (denFixed u 1) (16*radixFixed 1) q (1000*advanceFixed u 1 q 1)
    (base 6) (fitRootInput u q base prev T K) (T 1) (K 1) 4 (fun n => 16*(n%4))

theorem fitEnds_pass (k x : Nat) (lim : k+x ≤ q) :
    (liveTailBand (denFixed u 2) (16*radixFixed 2) q (1000*advanceFixed u 2 q 1)
      k x (base 5) prev (T 2 k x) (K 2 k)
      (fitSlots u q base prev T K) (fitExtra u q base prev T K) &&
    liveRootBand (denFixed u 1) (16*radixFixed 1) q (1000*advanceFixed u 1 q 1)
      k x (base 6) (fitRootInput u q base prev T K) (T 1 k x) (K 1 k)
      (fitHits u q base prev T K)) = true := by
  simp only [liveTailBand, liveRootBand, fitSlots, fitExtra, fitHits, Bool.and_eq_true]
  exact ⟨⟨liveBand_peak _ _ _ _ _ _ _ _ _ _ k x lim,
    liveBand_peak _ _ _ _ _ _ _ _ _ _ k x lim⟩,
    liveBand_peak _ _ _ _ _ _ _ _ _ _ k x lim⟩

#print axioms fitEnds_pass
end Uniform2754.LightPriceDigits
