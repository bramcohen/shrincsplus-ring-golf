import Uniform2754ChainWarmProofTraceStream32Q17S2
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream32Q17
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def cached3Grid : Proposal.Grid := eval% Proposal.stageGrid 32 17 1 6049611941341120408428180 3 cached2Grid
def cached3 : Bank := Proposal.retrieve cached3Grid
def r3 := patch s.q (s.rank 3 w3) cached3
def w4 := clip s.late r3
def kept3 := [146088658185380694210932570517467101443778737803,20480593773686426769452209402620118109705119477,662993947163173637589569438171667973287492783,5018821692950462943844794524911534822989397,19115589770696902398314269111875748641820,45531815982836283283700582713832539919,74980310103734886833952513355331151,90189693622227714360002189050952,81646721276962897268974934068,51134364438089721544198714,0,0,0,0,0,0,0,0]
def low3 := [533757191074394835776903159,590482430826025807762052792,541121962300013499761071548,357973550052479175086425566,364101773220464496518485578,198395688346791870534319158,155388829792320753110046275,64472861254231807905384430,10098074416460018210756563,47176771778066192635297,0,0,0,0,0,0,0,0]
def wild4 := [9977408489612722574413628958460691,2698778025733262985703915364743723,164886982993300051686593932049015,9137322011484283653762987541330,1200363410292477395310212739208,156019662398031956660686334859,14727436714738946927229081542,1007825641858782770988079252,50431310640029466194418793,1057869923914959747706147,10827011227220877792235,8819122778432237323,5522343685940114,2610932292098,902383473,215272,33,2]
def bill3 := pin s 3 w3 r3 d3 kept3 low3
def d4 := cache bill3 s.q wild4

theorem rows3 : (List.range (s.q+1)).all (part s 3 w3 cached3) = true := by
  rw [show List.range (s.q+1) = ([0] ++ ([1] ++ ([2] ++ ([3] ++ ([4] ++ ([5] ++ ([6] ++ ([7] ++ ([8] ++ ([9] ++ ([10] ++ ([11] ++ ([12] ++ ([13] ++ ([14] ++ ([15] ++ ([16] ++ ([17])))))))))))))))))) by decide +kernel]
  iterate 17 refine allChunk (by decide +kernel) ?_
  decide +kernel
theorem fineAt3 : (List.range (s.q+1)).map (gross (eligible w3) s.q) = kept3 := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12,13] ++ ([14,15] ++ ([16,17]))))))))) by decide +kernel]
  iterate 8 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem lowAt3 : (List.range (s.q+1)).map (gross (reject w4 r3) s.q) = low3 := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12,13] ++ ([14,15] ++ ([16,17]))))))))) by decide +kernel]
  iterate 8 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem billAt3 : (List.range (s.q+1)).map (bill3) = wild4 := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12,13] ++ ([14,15] ++ ([16,17]))))))))) by decide +kernel]
  iterate 8 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem h4 : Saved s 4 w4 d4 :=
  pinned (advance h3 (by decide) rows3) fineAt3 lowAt3 billAt3
#print axioms h4
