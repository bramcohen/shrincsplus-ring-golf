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

private def panel42At1Offer : Fin 5 → ℚ
  | 0 => (549675586022105617808089891856514214354269544696729289330039915246396225889673827731171492953736623271492963196493 / 11076333738223340129193232782513268771743488737833432129925056245596821528196026357252096000000000000000000000000000000000000000 : ℚ)
  | 1 => (798038270658944207017532315249685543731768536471912430155491854479427610028765818386954599200484869079640431507230961063021799496316414533301176522449824427091980466502110804817 / 437427783471771278111776964574004175702649123406255119485719905062236483260512847817031856389394670074599986017971980809739748463403614461346636204343296000000000000000000000000000000000000000 : ℚ)
  | 2 => (35603648312492690931113254323289024458031462559399919348825265175461992238268240809328964060241003150205331893888612472794034799004012260108263782847965902307264778452161774633 / 9331792714064453933051241910912089081656514632666775882362024641327711642890940753430012936307086294924799701716735590607781300552610441842061572359323648000000000000000000000000000000000000000 : ℚ)
  | 3 => (1032490620913087092792142622709134204440904750998399564737670512020486414995936648859052069222033620831194738832861835747931 / 3405371562400009393029500217668710764268527619156734042922505155654490758180716153126449375356563767269785600000000000000000000000000000000000000 : ℚ)
  | 4 => 0
private theorem panel42At1G0 : part4 2 1 0 ≤ panel42At1Offer 0 := by decide +kernel
private theorem panel42At1G1 : part4 2 1 1 ≤ panel42At1Offer 1 := by decide +kernel
private theorem panel42At1G2 : part4 2 1 2 ≤ panel42At1Offer 2 := by decide +kernel
private theorem panel42At1G3 : part4 2 1 3 ≤ panel42At1Offer 3 := by decide +kernel
private theorem panel42At1G4 : part4 2 1 4 ≤ panel42At1Offer 4 := by decide +kernel
theorem panel42At1 : tail 4 2 1 ≤ panel 4 2 1 := by
  have ok : ∑ g : Fin 5,panel42At1Offer g ≤ panel 4 2 1 := by decide +kernel
  rw [parts4]
  refine (sum_le_sum ?_).trans ok
  intro g _
  fin_cases g
  · exact panel42At1G0
  · exact panel42At1G1
  · exact panel42At1G2
  · exact panel42At1G3
  · exact panel42At1G4
private def panel42At2Offer : Fin 5 → ℚ
  | 0 => (19762115400132903213213423408869842171200435781377623584518043904342253258714469010438754627520578567828373141 / 273489721931440497017116858827488117820826882415640299504322376434489420449284601413632000000000000000000000000000000000000000 : ℚ)
  | 1 => (274194081196419104661028520187520005293787203449735983607150586147216123053176555805703576752933230145923164848698536263964567023131804902568812781832820451061723864043447797 / 97206174104838061802617103238667594600588694090278915441271090013830329613447299514895968086532148905466663559549329068831055214089692102521474712076288000000000000000000000000000000000000000 : ℚ)
  | 2 => (38119284141749245947924752130736079030029858140548194142176006158548091909386498858188415297660798266897160655263731973923107053460049455086273886500286613776565353993527687 / 6221195142709635955367494607274726054437676421777850588241349760885141095260627168953341957538057529949866467811157060405187533701740294561374381572882432000000000000000000000000000000000000000 : ℚ)
  | 3 => (42948314883868180483221473736704970360915341799774728166267774816306148277000962576217682082278351979946695063720479407 / 84083248454321219580975314016511376895519200473005778837592719892703475510634966743862947539668241167155200000000000000000000000000000000000000 : ℚ)
  | 4 => 0
private theorem panel42At2G0 : part4 2 2 0 ≤ panel42At2Offer 0 := by decide +kernel
private theorem panel42At2G1 : part4 2 2 1 ≤ panel42At2Offer 1 := by decide +kernel
private theorem panel42At2G2 : part4 2 2 2 ≤ panel42At2Offer 2 := by decide +kernel
private theorem panel42At2G3 : part4 2 2 3 ≤ panel42At2Offer 3 := by decide +kernel
private theorem panel42At2G4 : part4 2 2 4 ≤ panel42At2Offer 4 := by decide +kernel
theorem panel42At2 : tail 4 2 2 ≤ panel 4 2 2 := by
  have ok : ∑ g : Fin 5,panel42At2Offer g ≤ panel 4 2 2 := by decide +kernel
  rw [parts4]
  refine (sum_le_sum ?_).trans ok
  intro g _
  fin_cases g
  · exact panel42At2G0
  · exact panel42At2G1
  · exact panel42At2G2
  · exact panel42At2G3
  · exact panel42At2G4
private def panel42At3Offer : Fin 5 → ℚ
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
private theorem panel42At3G0 : part4 2 3 0 ≤ panel42At3Offer 0 := by decide +kernel
private theorem panel42At3G1 : part4 2 3 1 ≤ panel42At3Offer 1 := by decide +kernel
private theorem panel42At3G2 : part4 2 3 2 ≤ panel42At3Offer 2 := by decide +kernel
private theorem panel42At3G3 : part4 2 3 3 ≤ panel42At3Offer 3 := by decide +kernel
private theorem panel42At3G4 : part4 2 3 4 ≤ panel42At3Offer 4 := by decide +kernel
theorem panel42At3 : tail 4 2 3 ≤ panel 4 2 3 := by
  have ok : ∑ g : Fin 5,panel42At3Offer g ≤ panel 4 2 3 := by decide +kernel
  rw [parts4]
  refine (sum_le_sum ?_).trans ok
  intro g _
  fin_cases g
  · exact panel42At3G0
  · exact panel42At3G1
  · exact panel42At3G2
  · exact panel42At3G3
  · exact panel42At3G4
private def panel42At4Offer : Fin 5 → ℚ
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
private theorem panel42At4G0 : part4 2 4 0 ≤ panel42At4Offer 0 := by decide +kernel
private theorem panel42At4G1 : part4 2 4 1 ≤ panel42At4Offer 1 := by decide +kernel
private theorem panel42At4G2 : part4 2 4 2 ≤ panel42At4Offer 2 := by decide +kernel
private theorem panel42At4G3 : part4 2 4 3 ≤ panel42At4Offer 3 := by decide +kernel
private theorem panel42At4G4 : part4 2 4 4 ≤ panel42At4Offer 4 := by decide +kernel
theorem panel42At4 : tail 4 2 4 ≤ panel 4 2 4 := by
  have ok : ∑ g : Fin 5,panel42At4Offer g ≤ panel 4 2 4 := by decide +kernel
  rw [parts4]
  refine (sum_le_sum ?_).trans ok
  intro g _
  fin_cases g
  · exact panel42At4G0
  · exact panel42At4G1
  · exact panel42At4G2
  · exact panel42At4G3
  · exact panel42At4G4
theorem panel42 : ∀ f : Fin 4, tail 4 2 (f.val+1) ≤ panel 4 2 (f.val+1) := by
  intro f
  fin_cases f
  · exact panel42At1
  · exact panel42At2
  · exact panel42At3
  · exact panel42At4
private def panel43At1Offer : Fin 5 → ℚ
  | 0 => (5478715322466738125352690956748088970348018321168233320541355736050575181579646846482582097375707022009241284836917 / 24921750911002515290684773760654854736422849660125222292331376552592848438441059303817216000000000000000000000000000000000000000 : ℚ)
  | 1 => (547461866929653153932121504405038926949207512998902853652737423118969432504540699240431592368196053647451690324295070815287234485427318804324779071318214607668165063 / 165765938114938186008573273804815234940273332012359757256839014895314783666630034158906655795588248290869154674651319513994375053169435607040000000000000000000000000000000000000000 : ℚ)
  | 2 => (1174436514860655776864290717127845863156032824933198631571324286243288245591632776096351191198533955663735442182275780297717083 / 332555816640625917288037130631710035573098400308274808879150894106883863103585561828754821812164430397440000000000000000000000000000000000000000 : ℚ)
  | 3 => (5840496071893645144198372930453372884645640588915682165411854138192244481437074596065171607336611984675784911032005640686187 / 36056875366588334749724119951786349268725586555777183983885348706929902145442876915456522797893028124033024000000000000000000000000000000000000000 : ℚ)
  | 4 => 0
private theorem panel43At1G0 : part4 3 1 0 ≤ panel43At1Offer 0 := by decide +kernel
private theorem panel43At1G1 : part4 3 1 1 ≤ panel43At1Offer 1 := by decide +kernel
private theorem panel43At1G2 : part4 3 1 2 ≤ panel43At1Offer 2 := by decide +kernel
private theorem panel43At1G3 : part4 3 1 3 ≤ panel43At1Offer 3 := by decide +kernel
private theorem panel43At1G4 : part4 3 1 4 ≤ panel43At1Offer 4 := by decide +kernel
theorem panel43At1 : tail 4 3 1 ≤ panel 4 3 1 := by
  have ok : ∑ g : Fin 5,panel43At1Offer g ≤ panel 4 3 1 := by decide +kernel
  rw [parts4]
  refine (sum_le_sum ?_).trans ok
  intro g _
  fin_cases g
  · exact panel43At1G0
  · exact panel43At1G1
  · exact panel43At1G2
  · exact panel43At1G3
  · exact panel43At1G4
private def panel43At2Offer : Fin 5 → ℚ
  | 0 => (1829145228542686851280897505235897929704044869125691466716822717822743091317313606206827819844124858263179080333 / 5538166869111670064596616391256634385871744368916716064962528122798410764098013178626048000000000000000000000000000000000000000 : ℚ)
  | 1 => (190333939114681597198686003738050204605418336427401082919676915392364026970802595277347577297514975161670088872755374294619997419880435078509413102392882775749763 / 36836875136652930224127394178847829986727407113857723834853114421181063037028896479757034621241832953526478816589182114220972234037652357120000000000000000000000000000000000000000 : ℚ)
  | 2 => (28021857589759671634490044231248847650327881553779231174252589077871043256679936701741770673556178989520968296822045379241 / 4926752839120383959822772305654963489971828152715182353765198431213094268201267582648219582402436005888000000000000000000000000000000000000000 : ℚ)
  | 3 => (37200611922889459517187088729002375061437201203284599779693338459823213257560984688313194951188611367361687331414048666791 / 136214862496000375721180008706748430570741104766269361716900206226179630327228646125057975014262550690791424000000000000000000000000000000000000000 : ℚ)
  | 4 => 0
private theorem panel43At2G0 : part4 3 2 0 ≤ panel43At2Offer 0 := by decide +kernel
private theorem panel43At2G1 : part4 3 2 1 ≤ panel43At2Offer 1 := by decide +kernel
private theorem panel43At2G2 : part4 3 2 2 ≤ panel43At2Offer 2 := by decide +kernel
private theorem panel43At2G3 : part4 3 2 3 ≤ panel43At2Offer 3 := by decide +kernel
private theorem panel43At2G4 : part4 3 2 4 ≤ panel43At2Offer 4 := by decide +kernel
theorem panel43At2 : tail 4 3 2 ≤ panel 4 3 2 := by
  have ok : ∑ g : Fin 5,panel43At2Offer g ≤ panel 4 3 2 := by decide +kernel
  rw [parts4]
  refine (sum_le_sum ?_).trans ok
  intro g _
  fin_cases g
  · exact panel43At2G0
  · exact panel43At2G1
  · exact panel43At2G2
  · exact panel43At2G3
  · exact panel43At2G4
private def panel43At3Offer : Fin 5 → ℚ
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
private theorem panel43At3G0 : part4 3 3 0 ≤ panel43At3Offer 0 := by decide +kernel
private theorem panel43At3G1 : part4 3 3 1 ≤ panel43At3Offer 1 := by decide +kernel
private theorem panel43At3G2 : part4 3 3 2 ≤ panel43At3Offer 2 := by decide +kernel
private theorem panel43At3G3 : part4 3 3 3 ≤ panel43At3Offer 3 := by decide +kernel
private theorem panel43At3G4 : part4 3 3 4 ≤ panel43At3Offer 4 := by decide +kernel
theorem panel43At3 : tail 4 3 3 ≤ panel 4 3 3 := by
  have ok : ∑ g : Fin 5,panel43At3Offer g ≤ panel 4 3 3 := by decide +kernel
  rw [parts4]
  refine (sum_le_sum ?_).trans ok
  intro g _
  fin_cases g
  · exact panel43At3G0
  · exact panel43At3G1
  · exact panel43At3G2
  · exact panel43At3G3
  · exact panel43At3G4
private def panel43At4Offer : Fin 5 → ℚ
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
private theorem panel43At4G0 : part4 3 4 0 ≤ panel43At4Offer 0 := by decide +kernel
private theorem panel43At4G1 : part4 3 4 1 ≤ panel43At4Offer 1 := by decide +kernel
private theorem panel43At4G2 : part4 3 4 2 ≤ panel43At4Offer 2 := by decide +kernel
private theorem panel43At4G3 : part4 3 4 3 ≤ panel43At4Offer 3 := by decide +kernel
private theorem panel43At4G4 : part4 3 4 4 ≤ panel43At4Offer 4 := by decide +kernel
theorem panel43At4 : tail 4 3 4 ≤ panel 4 3 4 := by
  have ok : ∑ g : Fin 5,panel43At4Offer g ≤ panel 4 3 4 := by decide +kernel
  rw [parts4]
  refine (sum_le_sum ?_).trans ok
  intro g _
  fin_cases g
  · exact panel43At4G0
  · exact panel43At4G1
  · exact panel43At4G2
  · exact panel43At4G3
  · exact panel43At4G4
theorem panel43 : ∀ f : Fin 4, tail 4 3 (f.val+1) ≤ panel 4 3 (f.val+1) := by
  intro f
  fin_cases f
  · exact panel43At1
  · exact panel43At2
  · exact panel43At3
  · exact panel43At4
