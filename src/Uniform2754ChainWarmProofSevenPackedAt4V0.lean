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

private def panel40At1Offer : Fin 5 → ℚ
  | 0 => 0
  | 1 => (16443449299477550896767770472138120374784378210391318157989541572887158390717856559001670926232074157141794425468491745536460901952542410459820711429893089080390790992008306831 / 149894207673756875724619164184689870111627780138835741231979815415209046624632522847252286223975786133380312071497054820115577282601930861902290981897214361600000000000000000000000000000000000000 : ℚ)
  | 2 => (113992388981373978514623709222587126002053609385406359434417034416148518499406364365758615174106965486674703306248952801635347813754019768071452582263512930810515445444934347579 / 30698333731585408148402004825024485398861369372433559804309466197034812748724740679117268218670241000116287912242596827159670227476875440517589193092549501255680000000000000000000000000000000000000 : ℚ)
  | 3 => (13672824269325718521405090093429013828280547509001760232349771766989666038238636432601414834283946705549449928145444648394164830280502241137487492857436394560902548821410449 / 5053223659520231793975638654325018172652077262952026305236126122968693456580204227015188184143249547344244923825941864553032136210185257698368591455563703910400000000000000000000000000000000000000 : ℚ)
  | 4 => (534791935133541571741689671603486004887599913109609132568420300423462310074720937885364760432026420407770476857918650103650831585710635620862388958055771729435459 / 5315216491699462561721982662458649283982806973196506120074629211743467123978493031700065750384943850612898003170709607762132114743680032945768193064960000000000000000000000000000000000000 : ℚ)
private theorem panel40At1G0 : part4 0 1 0 ≤ panel40At1Offer 0 := by decide +kernel
private theorem panel40At1G1 : part4 0 1 1 ≤ panel40At1Offer 1 := by decide +kernel
private theorem panel40At1G2 : part4 0 1 2 ≤ panel40At1Offer 2 := by decide +kernel
private theorem panel40At1G3 : part4 0 1 3 ≤ panel40At1Offer 3 := by decide +kernel
private theorem panel40At1G4 : part4 0 1 4 ≤ panel40At1Offer 4 := by decide +kernel
theorem panel40At1 : tail 4 0 1 ≤ panel 4 0 1 := by
  have ok : ∑ g : Fin 5,panel40At1Offer g ≤ panel 4 0 1 := by decide +kernel
  rw [parts4]
  refine (sum_le_sum ?_).trans ok
  intro g _
  fin_cases g
  · exact panel40At1G0
  · exact panel40At1G1
  · exact panel40At1G2
  · exact panel40At1G3
  · exact panel40At1G4
private def panel40At2Offer : Fin 5 → ℚ
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => (3406318058175424023832418290468063725398725561207701481327517837092116624679751196722068537783607773297901126483558280914973449590513602680652158968508100187487 / 20079706746420191899838601169288230628379493009853467564726377022141986912807640341978026168120898991204281345311569629323610211253902346684013173800960000000000000000000000000000000000000 : ℚ)
private theorem panel40At2G0 : part4 0 2 0 ≤ panel40At2Offer 0 := by decide +kernel
private theorem panel40At2G1 : part4 0 2 1 ≤ panel40At2Offer 1 := by decide +kernel
private theorem panel40At2G2 : part4 0 2 2 ≤ panel40At2Offer 2 := by decide +kernel
private theorem panel40At2G3 : part4 0 2 3 ≤ panel40At2Offer 3 := by decide +kernel
private theorem panel40At2G4 : part4 0 2 4 ≤ panel40At2Offer 4 := by decide +kernel
theorem panel40At2 : tail 4 0 2 ≤ panel 4 0 2 := by
  have ok : ∑ g : Fin 5,panel40At2Offer g ≤ panel 4 0 2 := by decide +kernel
  rw [parts4]
  refine (sum_le_sum ?_).trans ok
  intro g _
  fin_cases g
  · exact panel40At2G0
  · exact panel40At2G1
  · exact panel40At2G2
  · exact panel40At2G3
  · exact panel40At2G4
private def panel40At3Offer : Fin 5 → ℚ
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
private theorem panel40At3G0 : part4 0 3 0 ≤ panel40At3Offer 0 := by decide +kernel
private theorem panel40At3G1 : part4 0 3 1 ≤ panel40At3Offer 1 := by decide +kernel
private theorem panel40At3G2 : part4 0 3 2 ≤ panel40At3Offer 2 := by decide +kernel
private theorem panel40At3G3 : part4 0 3 3 ≤ panel40At3Offer 3 := by decide +kernel
private theorem panel40At3G4 : part4 0 3 4 ≤ panel40At3Offer 4 := by decide +kernel
theorem panel40At3 : tail 4 0 3 ≤ panel 4 0 3 := by
  have ok : ∑ g : Fin 5,panel40At3Offer g ≤ panel 4 0 3 := by decide +kernel
  rw [parts4]
  refine (sum_le_sum ?_).trans ok
  intro g _
  fin_cases g
  · exact panel40At3G0
  · exact panel40At3G1
  · exact panel40At3G2
  · exact panel40At3G3
  · exact panel40At3G4
private def panel40At4Offer : Fin 5 → ℚ
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
private theorem panel40At4G0 : part4 0 4 0 ≤ panel40At4Offer 0 := by decide +kernel
private theorem panel40At4G1 : part4 0 4 1 ≤ panel40At4Offer 1 := by decide +kernel
private theorem panel40At4G2 : part4 0 4 2 ≤ panel40At4Offer 2 := by decide +kernel
private theorem panel40At4G3 : part4 0 4 3 ≤ panel40At4Offer 3 := by decide +kernel
private theorem panel40At4G4 : part4 0 4 4 ≤ panel40At4Offer 4 := by decide +kernel
theorem panel40At4 : tail 4 0 4 ≤ panel 4 0 4 := by
  have ok : ∑ g : Fin 5,panel40At4Offer g ≤ panel 4 0 4 := by decide +kernel
  rw [parts4]
  refine (sum_le_sum ?_).trans ok
  intro g _
  fin_cases g
  · exact panel40At4G0
  · exact panel40At4G1
  · exact panel40At4G2
  · exact panel40At4G3
  · exact panel40At4G4
theorem panel40 : ∀ f : Fin 4, tail 4 0 (f.val+1) ≤ panel 4 0 (f.val+1) := by
  intro f
  fin_cases f
  · exact panel40At1
  · exact panel40At2
  · exact panel40At3
  · exact panel40At4
private def panel41At1Offer : Fin 5 → ℚ
  | 0 => (6378176394001793931353655213789921623894177957116009385960765036477055484640193749081521247031686397844365516389 / 11076333738223340129193232782513268771743488737833432129925056245596821528196026357252096000000000000000000000000000000000000000 : ℚ)
  | 1 => (623297649680293750317398978359125091380467706344955011724817563783022248439603155677269195900060883499885981646822280322725416263434355524636457627279575570113053304322144974956641011 / 1630848979490474807883856506329425786814510247910532864603940391717474427276001848578104874116856553131177795337887956442857480834709007777496925883041692254208000000000000000000000000000000000000000 : ℚ)
  | 2 => (4722004197348459490036180292607391122272050905871699469267027698936481185313100051558629444500207815014538356015327225825158953384787243304329935538846482429978521561930094842981401 / 1467764081541427327095470855696483208133059223119479578143546352545726984548401663720294386705170897818060015804099160798571732751238106999747233294737523028787200000000000000000000000000000000000000 : ℚ)
  | 3 => (130904463507740034846885738788195863200507256766248333123694147270277493829768897883943428517435252485701093892256795476699714539142452860363913654474140276392710316499051098869 / 152892091827232013239111547468383667513860335741612456056619411723513227557125173304197331948455301856047918312926995916517888828253969479140336801535158648832000000000000000000000000000000000000000 : ℚ)
  | 4 => 0
private theorem panel41At1G0 : part4 1 1 0 ≤ panel41At1Offer 0 := by decide +kernel
private theorem panel41At1G1 : part4 1 1 1 ≤ panel41At1Offer 1 := by decide +kernel
private theorem panel41At1G2 : part4 1 1 2 ≤ panel41At1Offer 2 := by decide +kernel
private theorem panel41At1G3 : part4 1 1 3 ≤ panel41At1Offer 3 := by decide +kernel
private theorem panel41At1G4 : part4 1 1 4 ≤ panel41At1Offer 4 := by decide +kernel
theorem panel41At1 : tail 4 1 1 ≤ panel 4 1 1 := by
  have ok : ∑ g : Fin 5,panel41At1Offer g ≤ panel 4 1 1 := by decide +kernel
  rw [parts4]
  refine (sum_le_sum ?_).trans ok
  intro g _
  fin_cases g
  · exact panel41At1G0
  · exact panel41At1G1
  · exact panel41At1G2
  · exact panel41At1G3
  · exact panel41At1G4
private def panel41At2Offer : Fin 5 → ℚ
  | 0 => (51143352071909303902403679870225223209891556086143655634836413440915512748861607664717684924921702259907 / 88718551664610887873199673062550211230804568257668782278651289933333505768582807552000000000000000000000000000000000000000 : ℚ)
  | 1 => (2442782354288864660704958625483999957557844793279187781259545351915297640405973186665742461405414732910854673212318789607398761909754498822955193959877997901259499098958905599587 / 4263657462720195576166945114586734083175190190615772195042981416254835103989547316544065030370866805571706654478138448216620864927343811182998499040631875174400000000000000000000000000000000000000 : ℚ)
  | 2 => (10908954358378750926456675349748497912241580086382537331928643221153648693741883385651323072142727357233643075605734558731119465311203717381521389126297934960940845041356403941 / 2131828731360097788083472557293367041587595095307886097521490708127417551994773658272032515185433402785853327239069224108310432463671905591499249520315937587200000000000000000000000000000000000000 : ℚ)
  | 3 => (191571883635636372472030158387768581685837353857483553635799290030116188629811343714982563331363237479024456558139418293046994365853719463575932499241417462727871244230999 / 133239295710006111755217034830835440099224693456742881095093169257963596999673353642002032199089587674115832952441826506769402028979494099468703095019746099200000000000000000000000000000000000000 : ℚ)
  | 4 => 0
private theorem panel41At2G0 : part4 1 2 0 ≤ panel41At2Offer 0 := by decide +kernel
private theorem panel41At2G1 : part4 1 2 1 ≤ panel41At2Offer 1 := by decide +kernel
private theorem panel41At2G2 : part4 1 2 2 ≤ panel41At2Offer 2 := by decide +kernel
private theorem panel41At2G3 : part4 1 2 3 ≤ panel41At2Offer 3 := by decide +kernel
private theorem panel41At2G4 : part4 1 2 4 ≤ panel41At2Offer 4 := by decide +kernel
theorem panel41At2 : tail 4 1 2 ≤ panel 4 1 2 := by
  have ok : ∑ g : Fin 5,panel41At2Offer g ≤ panel 4 1 2 := by decide +kernel
  rw [parts4]
  refine (sum_le_sum ?_).trans ok
  intro g _
  fin_cases g
  · exact panel41At2G0
  · exact panel41At2G1
  · exact panel41At2G2
  · exact panel41At2G3
  · exact panel41At2G4
private def panel41At3Offer : Fin 5 → ℚ
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
private theorem panel41At3G0 : part4 1 3 0 ≤ panel41At3Offer 0 := by decide +kernel
private theorem panel41At3G1 : part4 1 3 1 ≤ panel41At3Offer 1 := by decide +kernel
private theorem panel41At3G2 : part4 1 3 2 ≤ panel41At3Offer 2 := by decide +kernel
private theorem panel41At3G3 : part4 1 3 3 ≤ panel41At3Offer 3 := by decide +kernel
private theorem panel41At3G4 : part4 1 3 4 ≤ panel41At3Offer 4 := by decide +kernel
theorem panel41At3 : tail 4 1 3 ≤ panel 4 1 3 := by
  have ok : ∑ g : Fin 5,panel41At3Offer g ≤ panel 4 1 3 := by decide +kernel
  rw [parts4]
  refine (sum_le_sum ?_).trans ok
  intro g _
  fin_cases g
  · exact panel41At3G0
  · exact panel41At3G1
  · exact panel41At3G2
  · exact panel41At3G3
  · exact panel41At3G4
private def panel41At4Offer : Fin 5 → ℚ
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
private theorem panel41At4G0 : part4 1 4 0 ≤ panel41At4Offer 0 := by decide +kernel
private theorem panel41At4G1 : part4 1 4 1 ≤ panel41At4Offer 1 := by decide +kernel
private theorem panel41At4G2 : part4 1 4 2 ≤ panel41At4Offer 2 := by decide +kernel
private theorem panel41At4G3 : part4 1 4 3 ≤ panel41At4Offer 3 := by decide +kernel
private theorem panel41At4G4 : part4 1 4 4 ≤ panel41At4Offer 4 := by decide +kernel
theorem panel41At4 : tail 4 1 4 ≤ panel 4 1 4 := by
  have ok : ∑ g : Fin 5,panel41At4Offer g ≤ panel 4 1 4 := by decide +kernel
  rw [parts4]
  refine (sum_le_sum ?_).trans ok
  intro g _
  fin_cases g
  · exact panel41At4G0
  · exact panel41At4G1
  · exact panel41At4G2
  · exact panel41At4G3
  · exact panel41At4G4
theorem panel41 : ∀ f : Fin 4, tail 4 1 (f.val+1) ≤ panel 4 1 (f.val+1) := by
  intro f
  fin_cases f
  · exact panel41At1
  · exact panel41At2
  · exact panel41At3
  · exact panel41At4
