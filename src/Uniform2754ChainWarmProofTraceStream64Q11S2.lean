import Uniform2754ChainWarmProofTraceStream64Q11S1
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream64Q11
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def cached2Grid : Proposal.Grid := eval% Proposal.stageGrid 64 11 1 39449749443630244342284215 2 cached1Grid
def cached2 : Bank := Proposal.retrieve cached2Grid
def r2 := patch s.q (s.rank 2 w2) cached2
def w3 := clip s.late r2
def kept2 := [12976678054016495221224948703173740149660853679815,1401990903528203177539975213437856786765353530671,38093643376236589140191206476376056675833609630,175698869469051720386666210628755745907118956,376541862810605656155490324814616482791324,470735325522402004939909310062270126055,376026517101452508793406309640067587,198950637168977026037927936600431,69653974839974171699242975533,0,0,0]
def low2 := [352123848638439849211860725,474470067131302478282553560,456551351754260306219029551,521950787544048801508886840,1367992459009347579582184169,988327454418952093398663821,527063505875315064254539955,185231488005987318403407832,13072158679065210042359339,16955280190457173630050,0,0]
def wild3 := [430810833865456860291774614717907,147361146759691510832443485027853,11326225873308181958353180856118,916758464408786022255184481859,137884678343314446009722515725,18878103226828097383967930122,2198085905042361516386974196,293132994191850466842722220,17663385533802987015541101,130711764025805748977308,1173618796884674594647,142679816005072632]
def bill2 := pin s 2 w2 r2 d2 kept2 low2
def d3 := cache bill2 s.q wild3

theorem check2L0 : List.all [0,1] (part s 2 w2 cached2) = true := by decide +kernel
theorem check2L1 : List.all [2,3] (part s 2 w2 cached2) = true := by decide +kernel
theorem check2L2 : List.all [4,5] (part s 2 w2 cached2) = true := by decide +kernel
theorem check2L3 : List.all [6,7] (part s 2 w2 cached2) = true := by decide +kernel
theorem check2L4 : List.all [8,9] (part s 2 w2 cached2) = true := by decide +kernel
theorem check2L5 : List.all [10,11] (part s 2 w2 cached2) = true := by decide +kernel
theorem rows2 : (List.range (s.q+1)).all (part s 2 w2 cached2) = true := by
  rw [show List.range (s.q+1) = ([0,1] ++ [2,3] ++ [4,5] ++ [6,7] ++ [8,9] ++ [10,11]) by decide +kernel]
  simp only [List.all_append,check2L0,check2L1,check2L2,check2L3,check2L4,check2L5,Bool.and_self]
theorem fineAt2Block0 : List.map (gross (eligible w2) s.q) [0,1,2,3] = (kept2.drop 0).take 4 := by decide +kernel
theorem fineAt2Block1 : List.map (gross (eligible w2) s.q) [4,5,6,7] = (kept2.drop 4).take 4 := by decide +kernel
theorem fineAt2Block2 : List.map (gross (eligible w2) s.q) [8,9,10,11] = (kept2.drop 8).take 4 := by decide +kernel
theorem fineAt2 : (List.range (s.q+1)).map (gross (eligible w2) s.q) = kept2 := by
  rw [show List.range (s.q+1) = ([0,1,2,3] ++ [4,5,6,7] ++ [8,9,10,11]) by decide +kernel]
  simp only [List.map_append,fineAt2Block0,fineAt2Block1,fineAt2Block2]
  decide +kernel
theorem lowAt2Block0 : List.map (gross (reject w3 r2) s.q) [0,1,2,3] = (low2.drop 0).take 4 := by decide +kernel
theorem lowAt2Block1 : List.map (gross (reject w3 r2) s.q) [4,5,6,7] = (low2.drop 4).take 4 := by decide +kernel
theorem lowAt2Block2 : List.map (gross (reject w3 r2) s.q) [8,9,10,11] = (low2.drop 8).take 4 := by decide +kernel
theorem lowAt2 : (List.range (s.q+1)).map (gross (reject w3 r2) s.q) = low2 := by
  rw [show List.range (s.q+1) = ([0,1,2,3] ++ [4,5,6,7] ++ [8,9,10,11]) by decide +kernel]
  simp only [List.map_append,lowAt2Block0,lowAt2Block1,lowAt2Block2]
  decide +kernel
theorem billAt2Block0 : List.map (bill2) [0,1,2,3] = (wild3.drop 0).take 4 := by decide +kernel
theorem billAt2Block1 : List.map (bill2) [4,5,6,7] = (wild3.drop 4).take 4 := by decide +kernel
theorem billAt2Block2 : List.map (bill2) [8,9,10,11] = (wild3.drop 8).take 4 := by decide +kernel
theorem billAt2 : (List.range (s.q+1)).map (bill2) = wild3 := by
  rw [show List.range (s.q+1) = ([0,1,2,3] ++ [4,5,6,7] ++ [8,9,10,11]) by decide +kernel]
  simp only [List.map_append,billAt2Block0,billAt2Block1,billAt2Block2]
  decide +kernel
theorem h3 : Saved s 3 w3 d3 :=
  pinned (advance h2 (by decide) rows2) fineAt2 lowAt2 billAt2
#print axioms h3
