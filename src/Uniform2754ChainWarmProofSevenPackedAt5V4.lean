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

private def panel54At1Offer : Fin 5 → ℚ
  | 0 => (6461962552016800497289799793308908314192301224981583183731851349467721580135320243022742894616478599959268982999 / 40562745623376489730932248959399177630896565202026728991424766524402422588608494960640000000000000000000000000000000000000000 : ℚ)
  | 1 => (120961615165954501616917568845080332289745553589426835091006559385790290889728164876227914053738451816589727220625059381 / 116143777258912770993089232581566333155997004467624289290682957777829327307496765335819738152960000000000000000000000000000000000000000 : ℚ)
  | 2 => (8102352020757486512639404420755152680222982492368776321908515315600760251840114873154677799559746546000574111037494755539 / 20297596230506952959474922523908083225897119159440601127877862189140860785130954701462086292246364160000000000000000000000000000000000000000 : ℚ)
  | 3 => 0
  | 4 => 0
private theorem panel54At1G0 : part5 4 1 0 ≤ panel54At1Offer 0 := by decide +kernel
private theorem panel54At1G1 : part5 4 1 1 ≤ panel54At1Offer 1 := by decide +kernel
private theorem panel54At1G2 : part5 4 1 2 ≤ panel54At1Offer 2 := by decide +kernel
private theorem panel54At1G3 : part5 4 1 3 ≤ panel54At1Offer 3 := by decide +kernel
private theorem panel54At1G4 : part5 4 1 4 ≤ panel54At1Offer 4 := by decide +kernel
theorem panel54At1 : tail 5 4 1 ≤ panel 5 4 1 := by
  have ok : ∑ g : Fin 5,panel54At1Offer g ≤ panel 5 4 1 := by decide +kernel
  rw [parts5]
  refine (sum_le_sum ?_).trans ok
  intro g _
  fin_cases g
  · exact panel54At1G0
  · exact panel54At1G1
  · exact panel54At1G2
  · exact panel54At1G3
  · exact panel54At1G4
private def panel54At2Offer : Fin 5 → ℚ
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
private theorem panel54At2G0 : part5 4 2 0 ≤ panel54At2Offer 0 := by decide +kernel
private theorem panel54At2G1 : part5 4 2 1 ≤ panel54At2Offer 1 := by decide +kernel
private theorem panel54At2G2 : part5 4 2 2 ≤ panel54At2Offer 2 := by decide +kernel
private theorem panel54At2G3 : part5 4 2 3 ≤ panel54At2Offer 3 := by decide +kernel
private theorem panel54At2G4 : part5 4 2 4 ≤ panel54At2Offer 4 := by decide +kernel
theorem panel54At2 : tail 5 4 2 ≤ panel 5 4 2 := by
  have ok : ∑ g : Fin 5,panel54At2Offer g ≤ panel 5 4 2 := by decide +kernel
  rw [parts5]
  refine (sum_le_sum ?_).trans ok
  intro g _
  fin_cases g
  · exact panel54At2G0
  · exact panel54At2G1
  · exact panel54At2G2
  · exact panel54At2G3
  · exact panel54At2G4
private def panel54At3Offer : Fin 5 → ℚ
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
private theorem panel54At3G0 : part5 4 3 0 ≤ panel54At3Offer 0 := by decide +kernel
private theorem panel54At3G1 : part5 4 3 1 ≤ panel54At3Offer 1 := by decide +kernel
private theorem panel54At3G2 : part5 4 3 2 ≤ panel54At3Offer 2 := by decide +kernel
private theorem panel54At3G3 : part5 4 3 3 ≤ panel54At3Offer 3 := by decide +kernel
private theorem panel54At3G4 : part5 4 3 4 ≤ panel54At3Offer 4 := by decide +kernel
theorem panel54At3 : tail 5 4 3 ≤ panel 5 4 3 := by
  have ok : ∑ g : Fin 5,panel54At3Offer g ≤ panel 5 4 3 := by decide +kernel
  rw [parts5]
  refine (sum_le_sum ?_).trans ok
  intro g _
  fin_cases g
  · exact panel54At3G0
  · exact panel54At3G1
  · exact panel54At3G2
  · exact panel54At3G3
  · exact panel54At3G4
private def panel54At4Offer : Fin 5 → ℚ
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
private theorem panel54At4G0 : part5 4 4 0 ≤ panel54At4Offer 0 := by decide +kernel
private theorem panel54At4G1 : part5 4 4 1 ≤ panel54At4Offer 1 := by decide +kernel
private theorem panel54At4G2 : part5 4 4 2 ≤ panel54At4Offer 2 := by decide +kernel
private theorem panel54At4G3 : part5 4 4 3 ≤ panel54At4Offer 3 := by decide +kernel
private theorem panel54At4G4 : part5 4 4 4 ≤ panel54At4Offer 4 := by decide +kernel
theorem panel54At4 : tail 5 4 4 ≤ panel 5 4 4 := by
  have ok : ∑ g : Fin 5,panel54At4Offer g ≤ panel 5 4 4 := by decide +kernel
  rw [parts5]
  refine (sum_le_sum ?_).trans ok
  intro g _
  fin_cases g
  · exact panel54At4G0
  · exact panel54At4G1
  · exact panel54At4G2
  · exact panel54At4G3
  · exact panel54At4G4
theorem panel54 : ∀ f : Fin 4, tail 5 4 (f.val+1) ≤ panel 5 4 (f.val+1) := by
  intro f
  fin_cases f
  · exact panel54At1
  · exact panel54At2
  · exact panel54At3
  · exact panel54At4
private def panel55At1Offer : Fin 5 → ℚ
  | 0 => (158786479166723336335718985689703481856678132059088421761882620848319020710038374739631354034685416970654968191 / 540836608311686529745763319458655701745287536027023053218996886992032301181446599475200000000000000000000000000000000000000 : ℚ)
  | 1 => (1852368386401210305013551596382586586447042489362681934493616918228376989640818153758913402922449025873119108005126910867 / 1393725327106953251917070790978795997871964053611491471488195493333951927689961184029836857835520000000000000000000000000000000000000000 : ℚ)
  | 2 => (4230938050457147951149623843664395351034574297986210637790077037257977005792668548011926093476135834745368610229787992379 / 11417397879660161039704643919698296814567129527185338134431297481391734191636162019572423539388579840000000000000000000000000000000000000000 : ℚ)
  | 3 => 0
  | 4 => 0
private theorem panel55At1G0 : part5 5 1 0 ≤ panel55At1Offer 0 := by decide +kernel
private theorem panel55At1G1 : part5 5 1 1 ≤ panel55At1Offer 1 := by decide +kernel
private theorem panel55At1G2 : part5 5 1 2 ≤ panel55At1Offer 2 := by decide +kernel
private theorem panel55At1G3 : part5 5 1 3 ≤ panel55At1Offer 3 := by decide +kernel
private theorem panel55At1G4 : part5 5 1 4 ≤ panel55At1Offer 4 := by decide +kernel
theorem panel55At1 : tail 5 5 1 ≤ panel 5 5 1 := by
  have ok : ∑ g : Fin 5,panel55At1Offer g ≤ panel 5 5 1 := by decide +kernel
  rw [parts5]
  refine (sum_le_sum ?_).trans ok
  intro g _
  fin_cases g
  · exact panel55At1G0
  · exact panel55At1G1
  · exact panel55At1G2
  · exact panel55At1G3
  · exact panel55At1G4
private def panel55At2Offer : Fin 5 → ℚ
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
private theorem panel55At2G0 : part5 5 2 0 ≤ panel55At2Offer 0 := by decide +kernel
private theorem panel55At2G1 : part5 5 2 1 ≤ panel55At2Offer 1 := by decide +kernel
private theorem panel55At2G2 : part5 5 2 2 ≤ panel55At2Offer 2 := by decide +kernel
private theorem panel55At2G3 : part5 5 2 3 ≤ panel55At2Offer 3 := by decide +kernel
private theorem panel55At2G4 : part5 5 2 4 ≤ panel55At2Offer 4 := by decide +kernel
theorem panel55At2 : tail 5 5 2 ≤ panel 5 5 2 := by
  have ok : ∑ g : Fin 5,panel55At2Offer g ≤ panel 5 5 2 := by decide +kernel
  rw [parts5]
  refine (sum_le_sum ?_).trans ok
  intro g _
  fin_cases g
  · exact panel55At2G0
  · exact panel55At2G1
  · exact panel55At2G2
  · exact panel55At2G3
  · exact panel55At2G4
private def panel55At3Offer : Fin 5 → ℚ
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
private theorem panel55At3G0 : part5 5 3 0 ≤ panel55At3Offer 0 := by decide +kernel
private theorem panel55At3G1 : part5 5 3 1 ≤ panel55At3Offer 1 := by decide +kernel
private theorem panel55At3G2 : part5 5 3 2 ≤ panel55At3Offer 2 := by decide +kernel
private theorem panel55At3G3 : part5 5 3 3 ≤ panel55At3Offer 3 := by decide +kernel
private theorem panel55At3G4 : part5 5 3 4 ≤ panel55At3Offer 4 := by decide +kernel
theorem panel55At3 : tail 5 5 3 ≤ panel 5 5 3 := by
  have ok : ∑ g : Fin 5,panel55At3Offer g ≤ panel 5 5 3 := by decide +kernel
  rw [parts5]
  refine (sum_le_sum ?_).trans ok
  intro g _
  fin_cases g
  · exact panel55At3G0
  · exact panel55At3G1
  · exact panel55At3G2
  · exact panel55At3G3
  · exact panel55At3G4
private def panel55At4Offer : Fin 5 → ℚ
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
private theorem panel55At4G0 : part5 5 4 0 ≤ panel55At4Offer 0 := by decide +kernel
private theorem panel55At4G1 : part5 5 4 1 ≤ panel55At4Offer 1 := by decide +kernel
private theorem panel55At4G2 : part5 5 4 2 ≤ panel55At4Offer 2 := by decide +kernel
private theorem panel55At4G3 : part5 5 4 3 ≤ panel55At4Offer 3 := by decide +kernel
private theorem panel55At4G4 : part5 5 4 4 ≤ panel55At4Offer 4 := by decide +kernel
theorem panel55At4 : tail 5 5 4 ≤ panel 5 5 4 := by
  have ok : ∑ g : Fin 5,panel55At4Offer g ≤ panel 5 5 4 := by decide +kernel
  rw [parts5]
  refine (sum_le_sum ?_).trans ok
  intro g _
  fin_cases g
  · exact panel55At4G0
  · exact panel55At4G1
  · exact panel55At4G2
  · exact panel55At4G3
  · exact panel55At4G4
theorem panel55 : ∀ f : Fin 4, tail 5 5 (f.val+1) ≤ panel 5 5 (f.val+1) := by
  intro f
  fin_cases f
  · exact panel55At1
  · exact panel55At2
  · exact panel55At3
  · exact panel55At4
