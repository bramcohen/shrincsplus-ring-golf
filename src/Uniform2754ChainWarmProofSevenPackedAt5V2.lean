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

private def panel52At1Offer : Fin 5 → ℚ
  | 0 => (11879417950298377394866183497827501895107953770528340090308244737498398833923980386651329288748248730629013141 / 801239419721017081104834547346156595178203757077071189954069462210418223972513480704000000000000000000000000000000000000000 : ℚ)
  | 1 => (117155878306860056586210803291798343698047835910402332822493149405888057052798543324337207756114444527641037920916907700687616094523500166248001217935830967803709519715289097 / 284783713197767759187354794644533968556412189717614010081848896524893543789396385297546781503512154996484365897117175006340982072528394831605882945536000000000000000000000000000000000000000 : ℚ)
  | 2 => (212346096656489605749274365422721433027969011321712049311520211902458411510374124609626567180926034485818529635691714566223736058302757578382523153000239104004530485355677999 / 437427783471771278111776964574004175702649123406255119485719905062236483260512847817031856389394670074599986017971980809739748463403614461346636204343296000000000000000000000000000000000000000 : ℚ)
  | 3 => (5812797721739171017473419901122467253092156153838685049940382280379830736706481697871501907171435227006946758464142577 / 3325558166406259172880371306317100355730984003082748088791508941068838631035855618287548218121644303974400000000000000000000000000000000000000 : ℚ)
  | 4 => 0
private theorem panel52At1G0 : part5 2 1 0 ≤ panel52At1Offer 0 := by decide +kernel
private theorem panel52At1G1 : part5 2 1 1 ≤ panel52At1Offer 1 := by decide +kernel
private theorem panel52At1G2 : part5 2 1 2 ≤ panel52At1Offer 2 := by decide +kernel
private theorem panel52At1G3 : part5 2 1 3 ≤ panel52At1Offer 3 := by decide +kernel
private theorem panel52At1G4 : part5 2 1 4 ≤ panel52At1Offer 4 := by decide +kernel
theorem panel52At1 : tail 5 2 1 ≤ panel 5 2 1 := by
  have ok : ∑ g : Fin 5,panel52At1Offer g ≤ panel 5 2 1 := by decide +kernel
  rw [parts5]
  refine (sum_le_sum ?_).trans ok
  intro g _
  fin_cases g
  · exact panel52At1G0
  · exact panel52At1G1
  · exact panel52At1G2
  · exact panel52At1G3
  · exact panel52At1G4
private def panel52At2Offer : Fin 5 → ℚ
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
private theorem panel52At2G0 : part5 2 2 0 ≤ panel52At2Offer 0 := by decide +kernel
private theorem panel52At2G1 : part5 2 2 1 ≤ panel52At2Offer 1 := by decide +kernel
private theorem panel52At2G2 : part5 2 2 2 ≤ panel52At2Offer 2 := by decide +kernel
private theorem panel52At2G3 : part5 2 2 3 ≤ panel52At2Offer 3 := by decide +kernel
private theorem panel52At2G4 : part5 2 2 4 ≤ panel52At2Offer 4 := by decide +kernel
theorem panel52At2 : tail 5 2 2 ≤ panel 5 2 2 := by
  have ok : ∑ g : Fin 5,panel52At2Offer g ≤ panel 5 2 2 := by decide +kernel
  rw [parts5]
  refine (sum_le_sum ?_).trans ok
  intro g _
  fin_cases g
  · exact panel52At2G0
  · exact panel52At2G1
  · exact panel52At2G2
  · exact panel52At2G3
  · exact panel52At2G4
private def panel52At3Offer : Fin 5 → ℚ
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
private theorem panel52At3G0 : part5 2 3 0 ≤ panel52At3Offer 0 := by decide +kernel
private theorem panel52At3G1 : part5 2 3 1 ≤ panel52At3Offer 1 := by decide +kernel
private theorem panel52At3G2 : part5 2 3 2 ≤ panel52At3Offer 2 := by decide +kernel
private theorem panel52At3G3 : part5 2 3 3 ≤ panel52At3Offer 3 := by decide +kernel
private theorem panel52At3G4 : part5 2 3 4 ≤ panel52At3Offer 4 := by decide +kernel
theorem panel52At3 : tail 5 2 3 ≤ panel 5 2 3 := by
  have ok : ∑ g : Fin 5,panel52At3Offer g ≤ panel 5 2 3 := by decide +kernel
  rw [parts5]
  refine (sum_le_sum ?_).trans ok
  intro g _
  fin_cases g
  · exact panel52At3G0
  · exact panel52At3G1
  · exact panel52At3G2
  · exact panel52At3G3
  · exact panel52At3G4
private def panel52At4Offer : Fin 5 → ℚ
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
private theorem panel52At4G0 : part5 2 4 0 ≤ panel52At4Offer 0 := by decide +kernel
private theorem panel52At4G1 : part5 2 4 1 ≤ panel52At4Offer 1 := by decide +kernel
private theorem panel52At4G2 : part5 2 4 2 ≤ panel52At4Offer 2 := by decide +kernel
private theorem panel52At4G3 : part5 2 4 3 ≤ panel52At4Offer 3 := by decide +kernel
private theorem panel52At4G4 : part5 2 4 4 ≤ panel52At4Offer 4 := by decide +kernel
theorem panel52At4 : tail 5 2 4 ≤ panel 5 2 4 := by
  have ok : ∑ g : Fin 5,panel52At4Offer g ≤ panel 5 2 4 := by decide +kernel
  rw [parts5]
  refine (sum_le_sum ?_).trans ok
  intro g _
  fin_cases g
  · exact panel52At4G0
  · exact panel52At4G1
  · exact panel52At4G2
  · exact panel52At4G3
  · exact panel52At4G4
theorem panel52 : ∀ f : Fin 4, tail 5 2 (f.val+1) ≤ panel 5 2 (f.val+1) := by
  intro f
  fin_cases f
  · exact panel52At1
  · exact panel52At2
  · exact panel52At3
  · exact panel52At4
private def panel53At1Offer : Fin 5 → ℚ
  | 0 => (1081181605791098787437778053994247855132257738478946503791306733653629596952339687178093141766527070481485640333 / 16225098249350595892372899583759671052358626080810691596569906609760969035443397984256000000000000000000000000000000000000000 : ℚ)
  | 1 => (1436613689327541167244932313764038421420900923843890396177467714794828866945437825354370883206111018817647669558591123957998274614261624797588742116470786043589813 / 1942569587284431867287968052400178534456328109519840905353582205804470121093320712799687372604549784658622906343570150554621582654329323520000000000000000000000000000000000000000 : ℚ)
  | 2 => (94493426555391840188892720349064878639988889577045667469775516025487629755068802797028058418782833597172144168364596350357 / 216507693125407498234399173588352887742902604367366412030697196684169181708063516815595587117294551040000000000000000000000000000000000000000 : ℚ)
  | 3 => (204948933243661766243694137102387315978951882691003004625718844424404252972614687474644092195606525342287211895861645773 / 1197200939906253302236933670274156128063154241109789311964943218784781907172908022583517358523791949430784000000000000000000000000000000000000000 : ℚ)
  | 4 => 0
private theorem panel53At1G0 : part5 3 1 0 ≤ panel53At1Offer 0 := by decide +kernel
private theorem panel53At1G1 : part5 3 1 1 ≤ panel53At1Offer 1 := by decide +kernel
private theorem panel53At1G2 : part5 3 1 2 ≤ panel53At1Offer 2 := by decide +kernel
private theorem panel53At1G3 : part5 3 1 3 ≤ panel53At1Offer 3 := by decide +kernel
private theorem panel53At1G4 : part5 3 1 4 ≤ panel53At1Offer 4 := by decide +kernel
theorem panel53At1 : tail 5 3 1 ≤ panel 5 3 1 := by
  have ok : ∑ g : Fin 5,panel53At1Offer g ≤ panel 5 3 1 := by decide +kernel
  rw [parts5]
  refine (sum_le_sum ?_).trans ok
  intro g _
  fin_cases g
  · exact panel53At1G0
  · exact panel53At1G1
  · exact panel53At1G2
  · exact panel53At1G3
  · exact panel53At1G4
private def panel53At2Offer : Fin 5 → ℚ
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
private theorem panel53At2G0 : part5 3 2 0 ≤ panel53At2Offer 0 := by decide +kernel
private theorem panel53At2G1 : part5 3 2 1 ≤ panel53At2Offer 1 := by decide +kernel
private theorem panel53At2G2 : part5 3 2 2 ≤ panel53At2Offer 2 := by decide +kernel
private theorem panel53At2G3 : part5 3 2 3 ≤ panel53At2Offer 3 := by decide +kernel
private theorem panel53At2G4 : part5 3 2 4 ≤ panel53At2Offer 4 := by decide +kernel
theorem panel53At2 : tail 5 3 2 ≤ panel 5 3 2 := by
  have ok : ∑ g : Fin 5,panel53At2Offer g ≤ panel 5 3 2 := by decide +kernel
  rw [parts5]
  refine (sum_le_sum ?_).trans ok
  intro g _
  fin_cases g
  · exact panel53At2G0
  · exact panel53At2G1
  · exact panel53At2G2
  · exact panel53At2G3
  · exact panel53At2G4
private def panel53At3Offer : Fin 5 → ℚ
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
private theorem panel53At3G0 : part5 3 3 0 ≤ panel53At3Offer 0 := by decide +kernel
private theorem panel53At3G1 : part5 3 3 1 ≤ panel53At3Offer 1 := by decide +kernel
private theorem panel53At3G2 : part5 3 3 2 ≤ panel53At3Offer 2 := by decide +kernel
private theorem panel53At3G3 : part5 3 3 3 ≤ panel53At3Offer 3 := by decide +kernel
private theorem panel53At3G4 : part5 3 3 4 ≤ panel53At3Offer 4 := by decide +kernel
theorem panel53At3 : tail 5 3 3 ≤ panel 5 3 3 := by
  have ok : ∑ g : Fin 5,panel53At3Offer g ≤ panel 5 3 3 := by decide +kernel
  rw [parts5]
  refine (sum_le_sum ?_).trans ok
  intro g _
  fin_cases g
  · exact panel53At3G0
  · exact panel53At3G1
  · exact panel53At3G2
  · exact panel53At3G3
  · exact panel53At3G4
private def panel53At4Offer : Fin 5 → ℚ
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
private theorem panel53At4G0 : part5 3 4 0 ≤ panel53At4Offer 0 := by decide +kernel
private theorem panel53At4G1 : part5 3 4 1 ≤ panel53At4Offer 1 := by decide +kernel
private theorem panel53At4G2 : part5 3 4 2 ≤ panel53At4Offer 2 := by decide +kernel
private theorem panel53At4G3 : part5 3 4 3 ≤ panel53At4Offer 3 := by decide +kernel
private theorem panel53At4G4 : part5 3 4 4 ≤ panel53At4Offer 4 := by decide +kernel
theorem panel53At4 : tail 5 3 4 ≤ panel 5 3 4 := by
  have ok : ∑ g : Fin 5,panel53At4Offer g ≤ panel 5 3 4 := by decide +kernel
  rw [parts5]
  refine (sum_le_sum ?_).trans ok
  intro g _
  fin_cases g
  · exact panel53At4G0
  · exact panel53At4G1
  · exact panel53At4G2
  · exact panel53At4G3
  · exact panel53At4G4
theorem panel53 : ∀ f : Fin 4, tail 5 3 (f.val+1) ≤ panel 5 3 (f.val+1) := by
  intro f
  fin_cases f
  · exact panel53At1
  · exact panel53At2
  · exact panel53At3
  · exact panel53At4
