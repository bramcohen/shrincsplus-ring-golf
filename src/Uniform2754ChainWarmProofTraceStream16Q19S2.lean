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

theorem check2L0 : List.all [0] (part s 2 w2 cached2) = true := by decide +kernel
theorem check2L1 : List.all [1] (part s 2 w2 cached2) = true := by decide +kernel
theorem check2L2 : List.all [2] (part s 2 w2 cached2) = true := by decide +kernel
theorem check2L3 : List.all [3] (part s 2 w2 cached2) = true := by decide +kernel
theorem check2L4 : List.all [4] (part s 2 w2 cached2) = true := by decide +kernel
theorem check2L5 : List.all [5] (part s 2 w2 cached2) = true := by decide +kernel
theorem check2L6 : List.all [6] (part s 2 w2 cached2) = true := by decide +kernel
theorem check2L7 : List.all [7] (part s 2 w2 cached2) = true := by decide +kernel
theorem check2L8 : List.all [8] (part s 2 w2 cached2) = true := by decide +kernel
theorem check2L9 : List.all [9] (part s 2 w2 cached2) = true := by decide +kernel
theorem check2L10 : List.all [10] (part s 2 w2 cached2) = true := by decide +kernel
theorem check2L11 : List.all [11] (part s 2 w2 cached2) = true := by decide +kernel
theorem check2L12 : List.all [12] (part s 2 w2 cached2) = true := by decide +kernel
theorem check2L13 : List.all [13] (part s 2 w2 cached2) = true := by decide +kernel
theorem check2L14 : List.all [14] (part s 2 w2 cached2) = true := by decide +kernel
theorem check2L15 : List.all [15] (part s 2 w2 cached2) = true := by decide +kernel
theorem check2L16 : List.all [16] (part s 2 w2 cached2) = true := by decide +kernel
theorem check2L17 : List.all [17] (part s 2 w2 cached2) = true := by decide +kernel
theorem check2L18 : List.all [18] (part s 2 w2 cached2) = true := by decide +kernel
theorem check2L19 : List.all [19] (part s 2 w2 cached2) = true := by decide +kernel
theorem rows2 : (List.range (s.q+1)).all (part s 2 w2 cached2) = true := by
  rw [show List.range (s.q+1) = ([0] ++ [1] ++ [2] ++ [3] ++ [4] ++ [5] ++ [6] ++ [7] ++ [8] ++ [9] ++ [10] ++ [11] ++ [12] ++ [13] ++ [14] ++ [15] ++ [16] ++ [17] ++ [18] ++ [19]) by decide +kernel]
  simp only [List.all_append,check2L0,check2L1,check2L2,check2L3,check2L4,check2L5,check2L6,check2L7,check2L8,check2L9,check2L10,check2L11,check2L12,check2L13,check2L14,check2L15,check2L16,check2L17,check2L18,check2L19,Bool.and_self]
theorem fineAt2Block0 : List.map (gross (eligible w2) s.q) [0,1] = (kept2.drop 0).take 2 := by decide +kernel
theorem fineAt2Block1 : List.map (gross (eligible w2) s.q) [2,3] = (kept2.drop 2).take 2 := by decide +kernel
theorem fineAt2Block2 : List.map (gross (eligible w2) s.q) [4,5] = (kept2.drop 4).take 2 := by decide +kernel
theorem fineAt2Block3 : List.map (gross (eligible w2) s.q) [6,7] = (kept2.drop 6).take 2 := by decide +kernel
theorem fineAt2Block4 : List.map (gross (eligible w2) s.q) [8,9] = (kept2.drop 8).take 2 := by decide +kernel
theorem fineAt2Block5 : List.map (gross (eligible w2) s.q) [10,11] = (kept2.drop 10).take 2 := by decide +kernel
theorem fineAt2Block6 : List.map (gross (eligible w2) s.q) [12,13] = (kept2.drop 12).take 2 := by decide +kernel
theorem fineAt2Block7 : List.map (gross (eligible w2) s.q) [14,15] = (kept2.drop 14).take 2 := by decide +kernel
theorem fineAt2Block8 : List.map (gross (eligible w2) s.q) [16,17] = (kept2.drop 16).take 2 := by decide +kernel
theorem fineAt2Block9 : List.map (gross (eligible w2) s.q) [18,19] = (kept2.drop 18).take 2 := by decide +kernel
theorem fineAt2 : (List.range (s.q+1)).map (gross (eligible w2) s.q) = kept2 := by
  rw [show List.range (s.q+1) = ([0,1] ++ [2,3] ++ [4,5] ++ [6,7] ++ [8,9] ++ [10,11] ++ [12,13] ++ [14,15] ++ [16,17] ++ [18,19]) by decide +kernel]
  simp only [List.map_append,fineAt2Block0,fineAt2Block1,fineAt2Block2,fineAt2Block3,fineAt2Block4,fineAt2Block5,fineAt2Block6,fineAt2Block7,fineAt2Block8,fineAt2Block9]
  decide +kernel
theorem lowAt2Block0 : List.map (gross (reject w3 r2) s.q) [0,1] = (low2.drop 0).take 2 := by decide +kernel
theorem lowAt2Block1 : List.map (gross (reject w3 r2) s.q) [2,3] = (low2.drop 2).take 2 := by decide +kernel
theorem lowAt2Block2 : List.map (gross (reject w3 r2) s.q) [4,5] = (low2.drop 4).take 2 := by decide +kernel
theorem lowAt2Block3 : List.map (gross (reject w3 r2) s.q) [6,7] = (low2.drop 6).take 2 := by decide +kernel
theorem lowAt2Block4 : List.map (gross (reject w3 r2) s.q) [8,9] = (low2.drop 8).take 2 := by decide +kernel
theorem lowAt2Block5 : List.map (gross (reject w3 r2) s.q) [10,11] = (low2.drop 10).take 2 := by decide +kernel
theorem lowAt2Block6 : List.map (gross (reject w3 r2) s.q) [12,13] = (low2.drop 12).take 2 := by decide +kernel
theorem lowAt2Block7 : List.map (gross (reject w3 r2) s.q) [14,15] = (low2.drop 14).take 2 := by decide +kernel
theorem lowAt2Block8 : List.map (gross (reject w3 r2) s.q) [16,17] = (low2.drop 16).take 2 := by decide +kernel
theorem lowAt2Block9 : List.map (gross (reject w3 r2) s.q) [18,19] = (low2.drop 18).take 2 := by decide +kernel
theorem lowAt2 : (List.range (s.q+1)).map (gross (reject w3 r2) s.q) = low2 := by
  rw [show List.range (s.q+1) = ([0,1] ++ [2,3] ++ [4,5] ++ [6,7] ++ [8,9] ++ [10,11] ++ [12,13] ++ [14,15] ++ [16,17] ++ [18,19]) by decide +kernel]
  simp only [List.map_append,lowAt2Block0,lowAt2Block1,lowAt2Block2,lowAt2Block3,lowAt2Block4,lowAt2Block5,lowAt2Block6,lowAt2Block7,lowAt2Block8,lowAt2Block9]
  decide +kernel
theorem billAt2Block0 : List.map (bill2) [0,1] = (wild3.drop 0).take 2 := by decide +kernel
theorem billAt2Block1 : List.map (bill2) [2,3] = (wild3.drop 2).take 2 := by decide +kernel
theorem billAt2Block2 : List.map (bill2) [4,5] = (wild3.drop 4).take 2 := by decide +kernel
theorem billAt2Block3 : List.map (bill2) [6,7] = (wild3.drop 6).take 2 := by decide +kernel
theorem billAt2Block4 : List.map (bill2) [8,9] = (wild3.drop 8).take 2 := by decide +kernel
theorem billAt2Block5 : List.map (bill2) [10,11] = (wild3.drop 10).take 2 := by decide +kernel
theorem billAt2Block6 : List.map (bill2) [12,13] = (wild3.drop 12).take 2 := by decide +kernel
theorem billAt2Block7 : List.map (bill2) [14,15] = (wild3.drop 14).take 2 := by decide +kernel
theorem billAt2Block8 : List.map (bill2) [16,17] = (wild3.drop 16).take 2 := by decide +kernel
theorem billAt2Block9 : List.map (bill2) [18,19] = (wild3.drop 18).take 2 := by decide +kernel
theorem billAt2 : (List.range (s.q+1)).map (bill2) = wild3 := by
  rw [show List.range (s.q+1) = ([0,1] ++ [2,3] ++ [4,5] ++ [6,7] ++ [8,9] ++ [10,11] ++ [12,13] ++ [14,15] ++ [16,17] ++ [18,19]) by decide +kernel]
  simp only [List.map_append,billAt2Block0,billAt2Block1,billAt2Block2,billAt2Block3,billAt2Block4,billAt2Block5,billAt2Block6,billAt2Block7,billAt2Block8,billAt2Block9]
  decide +kernel
theorem h3 : Saved s 3 w3 d3 :=
  pinned (advance h2 (by decide) rows2) fineAt2 lowAt2 billAt2
#print axioms h3
