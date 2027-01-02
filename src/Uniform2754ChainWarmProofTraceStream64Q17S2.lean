import Uniform2754ChainWarmProofTraceStream64Q17S1
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream64Q17
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def cached2Grid : Proposal.Grid := eval% Proposal.stageGrid 64 17 1 187294221244038542761253051 2 cached1Grid
def cached2 : Bank := Proposal.retrieve cached2Grid
def r2 := patch s.q (s.rank 2 w2) cached2
def w3 := clip s.late r2
def kept2 := [38252699722386811567785796479645650647271798645617,5002542388963091930365242410925527307258682010954,156177589952433671185150259428508580201062689391,1122722100481242434594636259991856939404338608,4060860858266811168251624584195442626362433,9194195632004575064410097230658449038985,14405998443056683744687228796482344147,16502554738577448973084375247635972,14252731652487153607388576686034,8718173433046633646791516853,0,0,0,0,0,0,0,0]
def low2 := [16455014652796860990380324990,16944459308860097854587037925,15741260911817108192568188715,13239061244800380407455954524,8735581568638020695006011030,7268697363175363637283817012,5584234852889228368941370172,2368414128344611155997103386,1143001303053879223655802417,11926583563449195694943407,0,0,0,0,0,0,0,0]
def wild3 := [711591227460314714111059818269202106,258393259564756214021376823576718771,21561835979011630791907356812577812,1870847724878338085731522458044424,278301789091552166885742468854684,36439983231439097285506137855027,3414904486517834115724752343984,223131638369114366438120395813,10584530404916449022270151977,248608426831624841952291110,2535390547753563019103269,2059811549635067597547,1286495623735241201,606705368987363,209162291237,49773489,7313,2]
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
theorem rows2 : (List.range (s.q+1)).all (part s 2 w2 cached2) = true := by
  rw [show List.range (s.q+1) = ([0] ++ [1] ++ [2] ++ [3] ++ [4] ++ [5] ++ [6] ++ [7] ++ [8] ++ [9] ++ [10] ++ [11] ++ [12] ++ [13] ++ [14] ++ [15] ++ [16] ++ [17]) by decide +kernel]
  simp only [List.all_append,check2L0,check2L1,check2L2,check2L3,check2L4,check2L5,check2L6,check2L7,check2L8,check2L9,check2L10,check2L11,check2L12,check2L13,check2L14,check2L15,check2L16,check2L17,Bool.and_self]
theorem fineAt2Block0 : List.map (gross (eligible w2) s.q) [0,1] = (kept2.drop 0).take 2 := by decide +kernel
theorem fineAt2Block1 : List.map (gross (eligible w2) s.q) [2,3] = (kept2.drop 2).take 2 := by decide +kernel
theorem fineAt2Block2 : List.map (gross (eligible w2) s.q) [4,5] = (kept2.drop 4).take 2 := by decide +kernel
theorem fineAt2Block3 : List.map (gross (eligible w2) s.q) [6,7] = (kept2.drop 6).take 2 := by decide +kernel
theorem fineAt2Block4 : List.map (gross (eligible w2) s.q) [8,9] = (kept2.drop 8).take 2 := by decide +kernel
theorem fineAt2Block5 : List.map (gross (eligible w2) s.q) [10,11] = (kept2.drop 10).take 2 := by decide +kernel
theorem fineAt2Block6 : List.map (gross (eligible w2) s.q) [12,13] = (kept2.drop 12).take 2 := by decide +kernel
theorem fineAt2Block7 : List.map (gross (eligible w2) s.q) [14,15] = (kept2.drop 14).take 2 := by decide +kernel
theorem fineAt2Block8 : List.map (gross (eligible w2) s.q) [16,17] = (kept2.drop 16).take 2 := by decide +kernel
theorem fineAt2 : (List.range (s.q+1)).map (gross (eligible w2) s.q) = kept2 := by
  rw [show List.range (s.q+1) = ([0,1] ++ [2,3] ++ [4,5] ++ [6,7] ++ [8,9] ++ [10,11] ++ [12,13] ++ [14,15] ++ [16,17]) by decide +kernel]
  simp only [List.map_append,fineAt2Block0,fineAt2Block1,fineAt2Block2,fineAt2Block3,fineAt2Block4,fineAt2Block5,fineAt2Block6,fineAt2Block7,fineAt2Block8]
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
theorem lowAt2 : (List.range (s.q+1)).map (gross (reject w3 r2) s.q) = low2 := by
  rw [show List.range (s.q+1) = ([0,1] ++ [2,3] ++ [4,5] ++ [6,7] ++ [8,9] ++ [10,11] ++ [12,13] ++ [14,15] ++ [16,17]) by decide +kernel]
  simp only [List.map_append,lowAt2Block0,lowAt2Block1,lowAt2Block2,lowAt2Block3,lowAt2Block4,lowAt2Block5,lowAt2Block6,lowAt2Block7,lowAt2Block8]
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
theorem billAt2 : (List.range (s.q+1)).map (bill2) = wild3 := by
  rw [show List.range (s.q+1) = ([0,1] ++ [2,3] ++ [4,5] ++ [6,7] ++ [8,9] ++ [10,11] ++ [12,13] ++ [14,15] ++ [16,17]) by decide +kernel]
  simp only [List.map_append,billAt2Block0,billAt2Block1,billAt2Block2,billAt2Block3,billAt2Block4,billAt2Block5,billAt2Block6,billAt2Block7,billAt2Block8]
  decide +kernel
theorem h3 : Saved s 3 w3 d3 :=
  pinned (advance h2 (by decide) rows2) fineAt2 lowAt2 billAt2
#print axioms h3
