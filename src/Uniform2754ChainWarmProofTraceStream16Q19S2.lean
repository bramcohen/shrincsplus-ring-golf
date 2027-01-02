import Uniform2754ChainWarmProofTraceStream16Q19S1
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream16Q19
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def cached2Grid : Proposal.Grid := eval% Proposal.stageGrid 16 19 1 15069632479549591020380023 2 cached1Grid
def cached2 : Bank := Proposal.retrieve cached2Grid
def r2 := patch s.q (s.rank 2 w2) cached2
def w3 := clip s.late r2
def kept2 := [875469816579308587160713424072236889433502103920359,124540836095845383979216462074729670007532863969911,4136300803319989122160288324797526402501350108482,34839222538259442697191551880882744080868084905,150850049186271719524674344724197906186121118,414774532654791948635172465839660975157520,799914893636302910444814940126225066761,1144039212086713383293703600702125013,1252799312073732334244440094068559,1011164930597318783380429777811,0,0,0,0,0,0,0,0,0,0]
def low2 := [1397533589639665680685717977,1477755508562204174975145483,1256338958614896134261490507,965665807612907734220570631,1011343998293533092329873854,689324126526761915135431348,535264336645563631965029803,351388244705695593491613151,178378223700734443617600765,54504948133292525130981277,0,0,0,0,0,0,0,0,0,0]
def wild3 := [36139911505920686857028662782934835806,16468357523809005209737030693759705614,1652713442331641627069243656315150007,170870552343124785591377529166955646,26326745922941758630136292982887675,3452718211688038818473508310292545,323177853442905640462597746535523,20936833150869075035537417853128,896563308987803030336684949537,22594494901854874330859515534,244307432349977999444578738,253169014048442547246575,209305455750105415731,137276508177760236,70558483449411,27828007664,8133863,1662,2,2]
def bill2 := pin s 2 w2 r2 d2 kept2 low2
def d3 := cache bill2 s.q wild3

theorem rows2 : (List.range (s.q+1)).all (part s 2 w2 cached2) = true := by
  rw [show List.range (s.q+1) = ([0] ++ ([1] ++ ([2] ++ ([3] ++ ([4] ++ ([5] ++ ([6] ++ ([7] ++ ([8] ++ ([9] ++ ([10] ++ ([11] ++ ([12] ++ ([13] ++ ([14] ++ ([15] ++ ([16] ++ ([17] ++ ([18] ++ ([19])))))))))))))))))))) by decide +kernel]
  iterate 19 refine allChunk (by decide +kernel) ?_
  decide +kernel
theorem fineAt2 : (List.range (s.q+1)).map (gross (eligible w2) s.q) = kept2 := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12,13] ++ ([14,15] ++ ([16,17] ++ ([18,19])))))))))) by decide +kernel]
  iterate 9 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem lowAt2 : (List.range (s.q+1)).map (gross (reject w3 r2) s.q) = low2 := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12,13] ++ ([14,15] ++ ([16,17] ++ ([18,19])))))))))) by decide +kernel]
  iterate 9 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem billAt2 : (List.range (s.q+1)).map (bill2) = wild3 := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12,13] ++ ([14,15] ++ ([16,17] ++ ([18,19])))))))))) by decide +kernel]
  iterate 9 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem h3 : Saved s 3 w3 d3 :=
  pinned (advance h2 (by decide) rows2) fineAt2 lowAt2 billAt2
#print axioms h3
