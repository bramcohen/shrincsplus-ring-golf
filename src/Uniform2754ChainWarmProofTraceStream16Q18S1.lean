import Uniform2754ChainWarmProofTraceStream16Q18S0
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream16Q18
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def cached1Grid : Proposal.Grid := eval% Proposal.stageGrid 16 18 1 7925875661574088883918455 1 cached0Grid
def cached1 : Bank := Proposal.retrieve cached1Grid
def r1 := patch s.q (s.rank 1 w1) cached1
def w2 := clip s.late r1
def kept1 := [559985014452002858796821504470805445939840874679730125,100885930447128119538379157318506748794994887147484396,3012630183156980280922654712243523383957613868198348,20207409285666185800875155923056801246322622878197,67836573477845131093651015948821204247075621830,142751226564103462504868177120333624747973270,208990113393309427808141071558225262180594,225495974604035424078976850840535411882,185351029256661318103803069998907700,112935658927138797401204084324664,0,0,0,0,0,0,0,0,0]
def low1 := [147921417541267041691574440,154523865235259185358521525,181325561645144110843671231,200210616399237418944859394,206078158439016682480992850,267521487411369327808604601,199231285967835420439811496,152588911856185733470551913,82323715373646751342656034,26011889748031748248460459,0,0,0,0,0,0,0,0,0]
def wild2 := [402580487755462473632058843345231130538,377659258375170601346286159208366959808,167732083986164897762675211584357669207,49556573906296828028207159411805802811,9781527820002587706247640539569494057,1322481120652104436294839753221872014,124333250662297457480407325143342445,8069419722222105435802526371875822,346068337186558879495257111487518,8711107500728992414699913883030,94008101249113798554346878787,86344491816834190246702138,62262848791737065570229,34881622552831674212,14885433969670971,4678229271595,1021331999,138405,10]
def bill1 := pin s 1 w1 r1 d1 kept1 low1
def d2 := cache bill1 s.q wild2

theorem check1L0 : List.all [0] (part s 1 w1 cached1) = true := by decide +kernel
theorem check1L1 : List.all [1] (part s 1 w1 cached1) = true := by decide +kernel
theorem check1L2 : List.all [2] (part s 1 w1 cached1) = true := by decide +kernel
theorem check1L3 : List.all [3] (part s 1 w1 cached1) = true := by decide +kernel
theorem check1L4 : List.all [4] (part s 1 w1 cached1) = true := by decide +kernel
theorem check1L5 : List.all [5] (part s 1 w1 cached1) = true := by decide +kernel
theorem check1L6 : List.all [6] (part s 1 w1 cached1) = true := by decide +kernel
theorem check1L7 : List.all [7] (part s 1 w1 cached1) = true := by decide +kernel
theorem check1L8 : List.all [8] (part s 1 w1 cached1) = true := by decide +kernel
theorem check1L9 : List.all [9] (part s 1 w1 cached1) = true := by decide +kernel
theorem check1L10 : List.all [10] (part s 1 w1 cached1) = true := by decide +kernel
theorem check1L11 : List.all [11] (part s 1 w1 cached1) = true := by decide +kernel
theorem check1L12 : List.all [12] (part s 1 w1 cached1) = true := by decide +kernel
theorem check1L13 : List.all [13] (part s 1 w1 cached1) = true := by decide +kernel
theorem check1L14 : List.all [14] (part s 1 w1 cached1) = true := by decide +kernel
theorem check1L15 : List.all [15] (part s 1 w1 cached1) = true := by decide +kernel
theorem check1L16 : List.all [16] (part s 1 w1 cached1) = true := by decide +kernel
theorem check1L17 : List.all [17] (part s 1 w1 cached1) = true := by decide +kernel
theorem check1L18 : List.all [18] (part s 1 w1 cached1) = true := by decide +kernel
theorem rows1 : (List.range (s.q+1)).all (part s 1 w1 cached1) = true := by
  rw [show List.range (s.q+1) = ([0] ++ [1] ++ [2] ++ [3] ++ [4] ++ [5] ++ [6] ++ [7] ++ [8] ++ [9] ++ [10] ++ [11] ++ [12] ++ [13] ++ [14] ++ [15] ++ [16] ++ [17] ++ [18]) by decide +kernel]
  simp only [List.all_append,check1L0,check1L1,check1L2,check1L3,check1L4,check1L5,check1L6,check1L7,check1L8,check1L9,check1L10,check1L11,check1L12,check1L13,check1L14,check1L15,check1L16,check1L17,check1L18,Bool.and_self]
theorem fineAt1Block0 : List.map (gross (eligible w1) s.q) [0,1] = (kept1.drop 0).take 2 := by decide +kernel
theorem fineAt1Block1 : List.map (gross (eligible w1) s.q) [2,3] = (kept1.drop 2).take 2 := by decide +kernel
theorem fineAt1Block2 : List.map (gross (eligible w1) s.q) [4,5] = (kept1.drop 4).take 2 := by decide +kernel
theorem fineAt1Block3 : List.map (gross (eligible w1) s.q) [6,7] = (kept1.drop 6).take 2 := by decide +kernel
theorem fineAt1Block4 : List.map (gross (eligible w1) s.q) [8,9] = (kept1.drop 8).take 2 := by decide +kernel
theorem fineAt1Block5 : List.map (gross (eligible w1) s.q) [10,11] = (kept1.drop 10).take 2 := by decide +kernel
theorem fineAt1Block6 : List.map (gross (eligible w1) s.q) [12,13] = (kept1.drop 12).take 2 := by decide +kernel
theorem fineAt1Block7 : List.map (gross (eligible w1) s.q) [14,15] = (kept1.drop 14).take 2 := by decide +kernel
theorem fineAt1Block8 : List.map (gross (eligible w1) s.q) [16,17] = (kept1.drop 16).take 2 := by decide +kernel
theorem fineAt1Block9 : List.map (gross (eligible w1) s.q) [18] = (kept1.drop 18).take 1 := by decide +kernel
theorem fineAt1 : (List.range (s.q+1)).map (gross (eligible w1) s.q) = kept1 := by
  rw [show List.range (s.q+1) = ([0,1] ++ [2,3] ++ [4,5] ++ [6,7] ++ [8,9] ++ [10,11] ++ [12,13] ++ [14,15] ++ [16,17] ++ [18]) by decide +kernel]
  simp only [List.map_append,fineAt1Block0,fineAt1Block1,fineAt1Block2,fineAt1Block3,fineAt1Block4,fineAt1Block5,fineAt1Block6,fineAt1Block7,fineAt1Block8,fineAt1Block9]
  decide +kernel
theorem lowAt1Block0 : List.map (gross (reject w2 r1) s.q) [0,1] = (low1.drop 0).take 2 := by decide +kernel
theorem lowAt1Block1 : List.map (gross (reject w2 r1) s.q) [2,3] = (low1.drop 2).take 2 := by decide +kernel
theorem lowAt1Block2 : List.map (gross (reject w2 r1) s.q) [4,5] = (low1.drop 4).take 2 := by decide +kernel
theorem lowAt1Block3 : List.map (gross (reject w2 r1) s.q) [6,7] = (low1.drop 6).take 2 := by decide +kernel
theorem lowAt1Block4 : List.map (gross (reject w2 r1) s.q) [8,9] = (low1.drop 8).take 2 := by decide +kernel
theorem lowAt1Block5 : List.map (gross (reject w2 r1) s.q) [10,11] = (low1.drop 10).take 2 := by decide +kernel
theorem lowAt1Block6 : List.map (gross (reject w2 r1) s.q) [12,13] = (low1.drop 12).take 2 := by decide +kernel
theorem lowAt1Block7 : List.map (gross (reject w2 r1) s.q) [14,15] = (low1.drop 14).take 2 := by decide +kernel
theorem lowAt1Block8 : List.map (gross (reject w2 r1) s.q) [16,17] = (low1.drop 16).take 2 := by decide +kernel
theorem lowAt1Block9 : List.map (gross (reject w2 r1) s.q) [18] = (low1.drop 18).take 1 := by decide +kernel
theorem lowAt1 : (List.range (s.q+1)).map (gross (reject w2 r1) s.q) = low1 := by
  rw [show List.range (s.q+1) = ([0,1] ++ [2,3] ++ [4,5] ++ [6,7] ++ [8,9] ++ [10,11] ++ [12,13] ++ [14,15] ++ [16,17] ++ [18]) by decide +kernel]
  simp only [List.map_append,lowAt1Block0,lowAt1Block1,lowAt1Block2,lowAt1Block3,lowAt1Block4,lowAt1Block5,lowAt1Block6,lowAt1Block7,lowAt1Block8,lowAt1Block9]
  decide +kernel
theorem billAt1Block0 : List.map (bill1) [0,1] = (wild2.drop 0).take 2 := by decide +kernel
theorem billAt1Block1 : List.map (bill1) [2,3] = (wild2.drop 2).take 2 := by decide +kernel
theorem billAt1Block2 : List.map (bill1) [4,5] = (wild2.drop 4).take 2 := by decide +kernel
theorem billAt1Block3 : List.map (bill1) [6,7] = (wild2.drop 6).take 2 := by decide +kernel
theorem billAt1Block4 : List.map (bill1) [8,9] = (wild2.drop 8).take 2 := by decide +kernel
theorem billAt1Block5 : List.map (bill1) [10,11] = (wild2.drop 10).take 2 := by decide +kernel
theorem billAt1Block6 : List.map (bill1) [12,13] = (wild2.drop 12).take 2 := by decide +kernel
theorem billAt1Block7 : List.map (bill1) [14,15] = (wild2.drop 14).take 2 := by decide +kernel
theorem billAt1Block8 : List.map (bill1) [16,17] = (wild2.drop 16).take 2 := by decide +kernel
theorem billAt1Block9 : List.map (bill1) [18] = (wild2.drop 18).take 1 := by decide +kernel
theorem billAt1 : (List.range (s.q+1)).map (bill1) = wild2 := by
  rw [show List.range (s.q+1) = ([0,1] ++ [2,3] ++ [4,5] ++ [6,7] ++ [8,9] ++ [10,11] ++ [12,13] ++ [14,15] ++ [16,17] ++ [18]) by decide +kernel]
  simp only [List.map_append,billAt1Block0,billAt1Block1,billAt1Block2,billAt1Block3,billAt1Block4,billAt1Block5,billAt1Block6,billAt1Block7,billAt1Block8,billAt1Block9]
  decide +kernel
theorem h2 : Saved s 2 w2 d2 :=
  pinned (advance h1 (by decide) rows1) fineAt1 lowAt1 billAt1
#print axioms h2
