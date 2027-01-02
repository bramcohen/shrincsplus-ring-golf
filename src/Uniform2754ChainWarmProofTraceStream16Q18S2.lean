import Uniform2754ChainWarmProofTraceStream16Q18S1
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream16Q18
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def cached2Grid : Proposal.Grid := eval% Proposal.stageGrid 16 18 1 7925875661574088883918455 2 cached1Grid
def cached2 : Bank := Proposal.retrieve cached2Grid
def r2 := patch s.q (s.rank 2 w2) cached2
def w3 := clip s.late r2
def kept2 := [755741471866360873351463024318765980428114350084373,105040470709832053901777528206355369658100668260813,3426387908257080719909767573697846529087833992415,27430948021707795189225531691090826032089311232,111961066621848046905975749895874998247040069,288433077187197410353403663882834973909822,518089574942653219672251845542551705190,685703592444866036706624614946645004,690058604641633951052520275000425,510394151508898126830022146855,0,0,0,0,0,0,0,0,0]
def low2 := [818317457875393421065673817,726584072629227011511285699,582890438813922369617009017,568152995971260034416507311,524472433968598687379113874,326780201483626417894727501,299011318525963166118655577,170452408681411382779060080,77631520712804265581398401,23107368936667805426399304,0,0,0,0,0,0,0,0,0]
def wild3 := [16733578462483081264579980032650731743,7600365152334755243923158872558340384,754372282576880148976419246241218306,77260160875145849939243606939889417,11899688752738320072897502916019429,1560841575434575898169342467866470,146061517310166558186376586561038,9458650091492120735296688336160,404727074492366274849414292065,10179851546903807904454599028,109435604276843935755645238,101312128089735787343988,73633299966564572670,41576591497107054,17881821491876,5663998615,1246223,172,2]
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
theorem rows2 : (List.range (s.q+1)).all (part s 2 w2 cached2) = true := by
  rw [show List.range (s.q+1) = ([0] ++ [1] ++ [2] ++ [3] ++ [4] ++ [5] ++ [6] ++ [7] ++ [8] ++ [9] ++ [10] ++ [11] ++ [12] ++ [13] ++ [14] ++ [15] ++ [16] ++ [17] ++ [18]) by decide +kernel]
  simp only [List.all_append,check2L0,check2L1,check2L2,check2L3,check2L4,check2L5,check2L6,check2L7,check2L8,check2L9,check2L10,check2L11,check2L12,check2L13,check2L14,check2L15,check2L16,check2L17,check2L18,Bool.and_self]
theorem fineAt2Block0 : List.map (gross (eligible w2) s.q) [0,1] = (kept2.drop 0).take 2 := by decide +kernel
theorem fineAt2Block1 : List.map (gross (eligible w2) s.q) [2,3] = (kept2.drop 2).take 2 := by decide +kernel
theorem fineAt2Block2 : List.map (gross (eligible w2) s.q) [4,5] = (kept2.drop 4).take 2 := by decide +kernel
theorem fineAt2Block3 : List.map (gross (eligible w2) s.q) [6,7] = (kept2.drop 6).take 2 := by decide +kernel
theorem fineAt2Block4 : List.map (gross (eligible w2) s.q) [8,9] = (kept2.drop 8).take 2 := by decide +kernel
theorem fineAt2Block5 : List.map (gross (eligible w2) s.q) [10,11] = (kept2.drop 10).take 2 := by decide +kernel
theorem fineAt2Block6 : List.map (gross (eligible w2) s.q) [12,13] = (kept2.drop 12).take 2 := by decide +kernel
theorem fineAt2Block7 : List.map (gross (eligible w2) s.q) [14,15] = (kept2.drop 14).take 2 := by decide +kernel
theorem fineAt2Block8 : List.map (gross (eligible w2) s.q) [16,17] = (kept2.drop 16).take 2 := by decide +kernel
theorem fineAt2Block9 : List.map (gross (eligible w2) s.q) [18] = (kept2.drop 18).take 1 := by decide +kernel
theorem fineAt2 : (List.range (s.q+1)).map (gross (eligible w2) s.q) = kept2 := by
  rw [show List.range (s.q+1) = ([0,1] ++ [2,3] ++ [4,5] ++ [6,7] ++ [8,9] ++ [10,11] ++ [12,13] ++ [14,15] ++ [16,17] ++ [18]) by decide +kernel]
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
theorem lowAt2Block9 : List.map (gross (reject w3 r2) s.q) [18] = (low2.drop 18).take 1 := by decide +kernel
theorem lowAt2 : (List.range (s.q+1)).map (gross (reject w3 r2) s.q) = low2 := by
  rw [show List.range (s.q+1) = ([0,1] ++ [2,3] ++ [4,5] ++ [6,7] ++ [8,9] ++ [10,11] ++ [12,13] ++ [14,15] ++ [16,17] ++ [18]) by decide +kernel]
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
theorem billAt2Block9 : List.map (bill2) [18] = (wild3.drop 18).take 1 := by decide +kernel
theorem billAt2 : (List.range (s.q+1)).map (bill2) = wild3 := by
  rw [show List.range (s.q+1) = ([0,1] ++ [2,3] ++ [4,5] ++ [6,7] ++ [8,9] ++ [10,11] ++ [12,13] ++ [14,15] ++ [16,17] ++ [18]) by decide +kernel]
  simp only [List.map_append,billAt2Block0,billAt2Block1,billAt2Block2,billAt2Block3,billAt2Block4,billAt2Block5,billAt2Block6,billAt2Block7,billAt2Block8,billAt2Block9]
  decide +kernel
theorem h3 : Saved s 3 w3 d3 :=
  pinned (advance h2 (by decide) rows2) fineAt2 lowAt2 billAt2
#print axioms h3
