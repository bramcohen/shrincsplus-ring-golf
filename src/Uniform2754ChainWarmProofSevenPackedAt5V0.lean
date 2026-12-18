import Uniform2754ChainWarmProofSevenPackedCore
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000
open Polynomial _root_.Uniform2754.ChainRimPack

open _root_.Short2755.Primary.RootGame.Alias29.Geometry

open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.PackedRow.MenuDP
open PhysicalSum.ChainRim (guide)
open PhysicalSum.ChainRim.Temperature (jointValid Current)

set_option maxHeartbeats 2000000
set_option maxRecDepth 26000
set_option exponentiation.threshold 65536
open Wide.History2754.Draws

namespace SevenPool.Packed



private def part5 (v f g : ℕ) :=
  ∑ w : Mask, if w.card=g then banded (7-5) (min (7-5) 2) (fun n =>
    if 5 < 5+n then 0 else scalar n fun n => ∑ j ∈ range (v+n+1),
      peak n (fun t => D3 w v n t j) *
      max 0 (scalar j fun j => bound 5 v n j f g)) else 0

private theorem parts5 (v f : ℕ) : tail 5 v f = ∑ g : Fin 5,part5 v f g.val := by
  unfold part5
  rw [sum_comm]
  apply sum_congr rfl
  intro w _
  have hc : w.card ≤ 4 := by simpa using card_le_univ w
  rw [sum_eq_single_of_mem (⟨w.card,by omega⟩ : Fin 5) (mem_univ _)]
  · simp [scalar_eq]
  intro g _ hg
  exact if_neg (fun e => hg (Fin.ext e.symm))

private def panel50At1Offer : Fin 5 → ℚ
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
private theorem panel50At1G0 : part5 0 1 0 ≤ panel50At1Offer 0 := by decide +kernel
private theorem panel50At1G1 : part5 0 1 1 ≤ panel50At1Offer 1 := by decide +kernel
private theorem panel50At1G2 : part5 0 1 2 ≤ panel50At1Offer 2 := by decide +kernel
private theorem panel50At1G3 : part5 0 1 3 ≤ panel50At1Offer 3 := by decide +kernel
private theorem panel50At1G4 : part5 0 1 4 ≤ panel50At1Offer 4 := by decide +kernel
theorem panel50At1 : tail 5 0 1 ≤ panel 5 0 1 := by
  have ok : ∑ g : Fin 5,panel50At1Offer g ≤ panel 5 0 1 := by decide +kernel
  rw [parts5]
  refine (sum_le_sum ?_).trans ok
  intro g _
  fin_cases g
  · exact panel50At1G0
  · exact panel50At1G1
  · exact panel50At1G2
  · exact panel50At1G3
  · exact panel50At1G4
private def panel50At2Offer : Fin 5 → ℚ
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
private theorem panel50At2G0 : part5 0 2 0 ≤ panel50At2Offer 0 := by decide +kernel
private theorem panel50At2G1 : part5 0 2 1 ≤ panel50At2Offer 1 := by decide +kernel
private theorem panel50At2G2 : part5 0 2 2 ≤ panel50At2Offer 2 := by decide +kernel
private theorem panel50At2G3 : part5 0 2 3 ≤ panel50At2Offer 3 := by decide +kernel
private theorem panel50At2G4 : part5 0 2 4 ≤ panel50At2Offer 4 := by decide +kernel
theorem panel50At2 : tail 5 0 2 ≤ panel 5 0 2 := by
  have ok : ∑ g : Fin 5,panel50At2Offer g ≤ panel 5 0 2 := by decide +kernel
  rw [parts5]
  refine (sum_le_sum ?_).trans ok
  intro g _
  fin_cases g
  · exact panel50At2G0
  · exact panel50At2G1
  · exact panel50At2G2
  · exact panel50At2G3
  · exact panel50At2G4
private def panel50At3Offer : Fin 5 → ℚ
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
private theorem panel50At3G0 : part5 0 3 0 ≤ panel50At3Offer 0 := by decide +kernel
private theorem panel50At3G1 : part5 0 3 1 ≤ panel50At3Offer 1 := by decide +kernel
private theorem panel50At3G2 : part5 0 3 2 ≤ panel50At3Offer 2 := by decide +kernel
private theorem panel50At3G3 : part5 0 3 3 ≤ panel50At3Offer 3 := by decide +kernel
private theorem panel50At3G4 : part5 0 3 4 ≤ panel50At3Offer 4 := by decide +kernel
theorem panel50At3 : tail 5 0 3 ≤ panel 5 0 3 := by
  have ok : ∑ g : Fin 5,panel50At3Offer g ≤ panel 5 0 3 := by decide +kernel
  rw [parts5]
  refine (sum_le_sum ?_).trans ok
  intro g _
  fin_cases g
  · exact panel50At3G0
  · exact panel50At3G1
  · exact panel50At3G2
  · exact panel50At3G3
  · exact panel50At3G4
private def panel50At4Offer : Fin 5 → ℚ
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
private theorem panel50At4G0 : part5 0 4 0 ≤ panel50At4Offer 0 := by decide +kernel
private theorem panel50At4G1 : part5 0 4 1 ≤ panel50At4Offer 1 := by decide +kernel
private theorem panel50At4G2 : part5 0 4 2 ≤ panel50At4Offer 2 := by decide +kernel
private theorem panel50At4G3 : part5 0 4 3 ≤ panel50At4Offer 3 := by decide +kernel
private theorem panel50At4G4 : part5 0 4 4 ≤ panel50At4Offer 4 := by decide +kernel
theorem panel50At4 : tail 5 0 4 ≤ panel 5 0 4 := by
  have ok : ∑ g : Fin 5,panel50At4Offer g ≤ panel 5 0 4 := by decide +kernel
  rw [parts5]
  refine (sum_le_sum ?_).trans ok
  intro g _
  fin_cases g
  · exact panel50At4G0
  · exact panel50At4G1
  · exact panel50At4G2
  · exact panel50At4G3
  · exact panel50At4G4
theorem panel50 : ∀ f : Fin 4, tail 5 0 (f.val+1) ≤ panel 5 0 (f.val+1) := by
  intro f
  fin_cases f
  · exact panel50At1
  · exact panel50At2
  · exact panel50At3
  · exact panel50At4
private def panel51At1Offer : Fin 5 → ℚ
  | 0 => (540803393612143921934563568961718750365017686570987846121153703548667547385531827800142499799365232818419 / 4418599741108550079622249341982481223409211895645613179893765416601571088083714048000000000000000000000000000000000000000 : ℚ)
  | 1 => (32418756242992859453652354183391881737683902797684236034779954267766586090854088257553129900292608996287622452361872449039513033318405231212302722753314080333884281507900399307663 / 374735519184392189311547910461724675279069450347089353079949538538022616561581307118130715559939465333450780178742637050288943206504827154755727454743035904000000000000000000000000000000000000000 : ℚ)
  | 2 => (129193168772866961182767697955888076819388658912549509293307276546898648993015924084427218381549945924320047658731649975957724008227947385763584068306178605553311025427220796677 / 299788415347513751449238328369379740223255560277671482463959630830418093249265045694504572447951572266760624142994109640231154565203861723804581963794428723200000000000000000000000000000000000000 : ℚ)
  | 3 => (2086338739670280281752185164795727040345801800875603579199789398405466229903473162602902208680127168565986916581049514119105182187107520257635899534139314726695075377056563 / 156752112600007190300255335095100517763793757007932801288344905009368937646674533696472979057752456087195097591108031184434590622328816587610238935317348352000000000000000000000000000000000000000 : ℚ)
  | 4 => 0
private theorem panel51At1G0 : part5 1 1 0 ≤ panel51At1Offer 0 := by decide +kernel
private theorem panel51At1G1 : part5 1 1 1 ≤ panel51At1Offer 1 := by decide +kernel
private theorem panel51At1G2 : part5 1 1 2 ≤ panel51At1Offer 2 := by decide +kernel
private theorem panel51At1G3 : part5 1 1 3 ≤ panel51At1Offer 3 := by decide +kernel
private theorem panel51At1G4 : part5 1 1 4 ≤ panel51At1Offer 4 := by decide +kernel
theorem panel51At1 : tail 5 1 1 ≤ panel 5 1 1 := by
  have ok : ∑ g : Fin 5,panel51At1Offer g ≤ panel 5 1 1 := by decide +kernel
  rw [parts5]
  refine (sum_le_sum ?_).trans ok
  intro g _
  fin_cases g
  · exact panel51At1G0
  · exact panel51At1G1
  · exact panel51At1G2
  · exact panel51At1G3
  · exact panel51At1G4
private def panel51At2Offer : Fin 5 → ℚ
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
private theorem panel51At2G0 : part5 1 2 0 ≤ panel51At2Offer 0 := by decide +kernel
private theorem panel51At2G1 : part5 1 2 1 ≤ panel51At2Offer 1 := by decide +kernel
private theorem panel51At2G2 : part5 1 2 2 ≤ panel51At2Offer 2 := by decide +kernel
private theorem panel51At2G3 : part5 1 2 3 ≤ panel51At2Offer 3 := by decide +kernel
private theorem panel51At2G4 : part5 1 2 4 ≤ panel51At2Offer 4 := by decide +kernel
theorem panel51At2 : tail 5 1 2 ≤ panel 5 1 2 := by
  have ok : ∑ g : Fin 5,panel51At2Offer g ≤ panel 5 1 2 := by decide +kernel
  rw [parts5]
  refine (sum_le_sum ?_).trans ok
  intro g _
  fin_cases g
  · exact panel51At2G0
  · exact panel51At2G1
  · exact panel51At2G2
  · exact panel51At2G3
  · exact panel51At2G4
private def panel51At3Offer : Fin 5 → ℚ
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
private theorem panel51At3G0 : part5 1 3 0 ≤ panel51At3Offer 0 := by decide +kernel
private theorem panel51At3G1 : part5 1 3 1 ≤ panel51At3Offer 1 := by decide +kernel
private theorem panel51At3G2 : part5 1 3 2 ≤ panel51At3Offer 2 := by decide +kernel
private theorem panel51At3G3 : part5 1 3 3 ≤ panel51At3Offer 3 := by decide +kernel
private theorem panel51At3G4 : part5 1 3 4 ≤ panel51At3Offer 4 := by decide +kernel
theorem panel51At3 : tail 5 1 3 ≤ panel 5 1 3 := by
  have ok : ∑ g : Fin 5,panel51At3Offer g ≤ panel 5 1 3 := by decide +kernel
  rw [parts5]
  refine (sum_le_sum ?_).trans ok
  intro g _
  fin_cases g
  · exact panel51At3G0
  · exact panel51At3G1
  · exact panel51At3G2
  · exact panel51At3G3
  · exact panel51At3G4
private def panel51At4Offer : Fin 5 → ℚ
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
private theorem panel51At4G0 : part5 1 4 0 ≤ panel51At4Offer 0 := by decide +kernel
private theorem panel51At4G1 : part5 1 4 1 ≤ panel51At4Offer 1 := by decide +kernel
private theorem panel51At4G2 : part5 1 4 2 ≤ panel51At4Offer 2 := by decide +kernel
private theorem panel51At4G3 : part5 1 4 3 ≤ panel51At4Offer 3 := by decide +kernel
private theorem panel51At4G4 : part5 1 4 4 ≤ panel51At4Offer 4 := by decide +kernel
theorem panel51At4 : tail 5 1 4 ≤ panel 5 1 4 := by
  have ok : ∑ g : Fin 5,panel51At4Offer g ≤ panel 5 1 4 := by decide +kernel
  rw [parts5]
  refine (sum_le_sum ?_).trans ok
  intro g _
  fin_cases g
  · exact panel51At4G0
  · exact panel51At4G1
  · exact panel51At4G2
  · exact panel51At4G3
  · exact panel51At4G4
theorem panel51 : ∀ f : Fin 4, tail 5 1 (f.val+1) ≤ panel 5 1 (f.val+1) := by
  intro f
  fin_cases f
  · exact panel51At1
  · exact panel51At2
  · exact panel51At3
  · exact panel51At4
