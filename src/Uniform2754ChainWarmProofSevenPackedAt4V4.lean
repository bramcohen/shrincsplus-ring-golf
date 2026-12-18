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



private def part4 (v f g : ℕ) :=
  ∑ w : Mask, if w.card=g then banded (7-4) (min (7-4) 2) (fun n =>
    if 5 < 4+n then 0 else scalar n fun n => ∑ j ∈ range (v+n+1),
      peak n (fun t => D3 w v n t j) *
      max 0 (scalar j fun j => bound 4 v n j f g)) else 0

private theorem parts4 (v f : ℕ) : tail 4 v f = ∑ g : Fin 5,part4 v f g.val := by
  unfold part4
  rw [sum_comm]
  apply sum_congr rfl
  intro w _
  have hc : w.card ≤ 4 := by simpa using card_le_univ w
  rw [sum_eq_single_of_mem (⟨w.card,by omega⟩ : Fin 5) (mem_univ _)]
  · simp [scalar_eq]
  intro g _ hg
  exact if_neg (fun e => hg (Fin.ext e.symm))

private def panel44At1Offer : Fin 5 → ℚ
  | 0 => (32575206726390505303655715647184362490500547334161108843624588340519913177929952710322243560012302642786200595555407 / 62304377277506288226711934401637136841057124150313055730828441381482121096102648259543040000000000000000000000000000000000000000 : ℚ)
  | 1 => (416713100063130295089012905644385670175972238372565835520265208919012499923385194604332849388565663207623308418422448635069 / 89198420934845008122692530622642943863805699431135454175244511573372923372157515777909558901473280000000000000000000000000000000000000000 : ℚ)
  | 2 => (244776316938643707893834295106819225456873216550528540851129927497447188505115545168311330326005892582280479370203571216254811 / 74825058744140831389808354392134758003947140069361831997808951174048869198306751411469834907736996839424000000000000000000000000000000000000000 : ℚ)
  | 3 => (57061074190039059555560530063652863864773412786631515929406311864761514645081623080283693040446791491048066797316398878303853 / 576910005865413355995585919228581588299609384892434943742165579310878434327086030647304364766288449984528384000000000000000000000000000000000000000 : ℚ)
  | 4 => 0
private theorem panel44At1G0 : part4 4 1 0 ≤ panel44At1Offer 0 := by decide +kernel
private theorem panel44At1G1 : part4 4 1 1 ≤ panel44At1Offer 1 := by decide +kernel
private theorem panel44At1G2 : part4 4 1 2 ≤ panel44At1Offer 2 := by decide +kernel
private theorem panel44At1G3 : part4 4 1 3 ≤ panel44At1Offer 3 := by decide +kernel
private theorem panel44At1G4 : part4 4 1 4 ≤ panel44At1Offer 4 := by decide +kernel
theorem panel44At1 : tail 4 4 1 ≤ panel 4 4 1 := by
  have ok : ∑ g : Fin 5,panel44At1Offer g ≤ panel 4 4 1 := by decide +kernel
  rw [parts4]
  refine (sum_le_sum ?_).trans ok
  intro g _
  fin_cases g
  · exact panel44At1G0
  · exact panel44At1G1
  · exact panel44At1G2
  · exact panel44At1G3
  · exact panel44At1G4
private def panel44At2Offer : Fin 5 → ℚ
  | 0 => (11032245401566999915195670419547726042942939153682112737403820624260397234738826527182094638670135782035377782999 / 13845417172779175161491540978141585964679360922291790162406320306996026910245032946565120000000000000000000000000000000000000000 : ℚ)
  | 1 => (388854770017349671613456676352512490943078548266753785384603977856721125300349089641834062602433638624249732823514052759 / 52858323516945189998632610739343966734107081144376565437181932784220991627945194535057516386058240000000000000000000000000000000000000000 : ℚ)
  | 2 => (48778010723914220078070707738556056267018818593989799657837522685390453146496910986482590092234570990582427683070757370411 / 9237661573350719924667698073103056543697177786340966913309747058524551752877376717465411717004567511040000000000000000000000000000000000000000 : ℚ)
  | 3 => (363446332420630952583188089577406776208747852144149782989849120157716653790328809428558554397750264274191508263161776294929 / 2179437799936006011538880139307974889131857676260309787470403299618874085235658338000927600228200811052662784000000000000000000000000000000000000000 : ℚ)
  | 4 => 0
private theorem panel44At2G0 : part4 4 2 0 ≤ panel44At2Offer 0 := by decide +kernel
private theorem panel44At2G1 : part4 4 2 1 ≤ panel44At2Offer 1 := by decide +kernel
private theorem panel44At2G2 : part4 4 2 2 ≤ panel44At2Offer 2 := by decide +kernel
private theorem panel44At2G3 : part4 4 2 3 ≤ panel44At2Offer 3 := by decide +kernel
private theorem panel44At2G4 : part4 4 2 4 ≤ panel44At2Offer 4 := by decide +kernel
theorem panel44At2 : tail 4 4 2 ≤ panel 4 4 2 := by
  have ok : ∑ g : Fin 5,panel44At2Offer g ≤ panel 4 4 2 := by decide +kernel
  rw [parts4]
  refine (sum_le_sum ?_).trans ok
  intro g _
  fin_cases g
  · exact panel44At2G0
  · exact panel44At2G1
  · exact panel44At2G2
  · exact panel44At2G3
  · exact panel44At2G4
private def panel44At3Offer : Fin 5 → ℚ
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
private theorem panel44At3G0 : part4 4 3 0 ≤ panel44At3Offer 0 := by decide +kernel
private theorem panel44At3G1 : part4 4 3 1 ≤ panel44At3Offer 1 := by decide +kernel
private theorem panel44At3G2 : part4 4 3 2 ≤ panel44At3Offer 2 := by decide +kernel
private theorem panel44At3G3 : part4 4 3 3 ≤ panel44At3Offer 3 := by decide +kernel
private theorem panel44At3G4 : part4 4 3 4 ≤ panel44At3Offer 4 := by decide +kernel
theorem panel44At3 : tail 4 4 3 ≤ panel 4 4 3 := by
  have ok : ∑ g : Fin 5,panel44At3Offer g ≤ panel 4 4 3 := by decide +kernel
  rw [parts4]
  refine (sum_le_sum ?_).trans ok
  intro g _
  fin_cases g
  · exact panel44At3G0
  · exact panel44At3G1
  · exact panel44At3G2
  · exact panel44At3G3
  · exact panel44At3G4
private def panel44At4Offer : Fin 5 → ℚ
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
private theorem panel44At4G0 : part4 4 4 0 ≤ panel44At4Offer 0 := by decide +kernel
private theorem panel44At4G1 : part4 4 4 1 ≤ panel44At4Offer 1 := by decide +kernel
private theorem panel44At4G2 : part4 4 4 2 ≤ panel44At4Offer 2 := by decide +kernel
private theorem panel44At4G3 : part4 4 4 3 ≤ panel44At4Offer 3 := by decide +kernel
private theorem panel44At4G4 : part4 4 4 4 ≤ panel44At4Offer 4 := by decide +kernel
theorem panel44At4 : tail 4 4 4 ≤ panel 4 4 4 := by
  have ok : ∑ g : Fin 5,panel44At4Offer g ≤ panel 4 4 4 := by decide +kernel
  rw [parts4]
  refine (sum_le_sum ?_).trans ok
  intro g _
  fin_cases g
  · exact panel44At4G0
  · exact panel44At4G1
  · exact panel44At4G2
  · exact panel44At4G3
  · exact panel44At4G4
theorem panel44 : ∀ f : Fin 4, tail 4 4 (f.val+1) ≤ panel 4 4 (f.val+1) := by
  intro f
  fin_cases f
  · exact panel44At1
  · exact panel44At2
  · exact panel44At3
  · exact panel44At4
