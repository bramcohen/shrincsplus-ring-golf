import Uniform2754ChainWarmProofTraceStream64Q14S1
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream64Q14
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def cached2Grid : Proposal.Grid := eval% Proposal.stageGrid 64 14 1 62889912767650867644102414 2 cached1Grid
def cached2 : Bank := Proposal.retrieve cached2Grid
def r2 := patch s.q (s.rank 2 w2) cached2
def w3 := clip s.late r2
def kept2 := [23364835496960580849792236402156760908099138895817,2801719205076155807463661887588863184083136806042,82095420745508235979414373914127342940435521013,487138143351891131955032122274825371954742244,1408073847227428242740690443186122865522026,2481315252918129809424464034065743386394,2942533023908663576823305922940239344,2469890732663814293375147808597170,1503657929013583702557318377212,580347958112936126393210764,0,0,0,0,0]
def low2 := [3970276197266257659583703897,3812095850712464824731848818,3757363014130601945191794533,4002922563161974186797825880,2900823953147618270171963621,2272876900318570729995799740,1372975707209599895358192444,513101095706743429211445364,137507445789168277495319206,785222901414057430229070,0,0,0,0,0]
def wild3 := [36317118150176902136325259236422497,12834171575366617266357545642614053,1030078270895326241823611587386155,86588344835559120437349940840270,12902013376764768494773125787298,1692219646688316039487105890044,159396313008980451039354694428,10732762954707845456687518090,573548903166691636044826974,11655388667522600247906632,114333018920654937639233,54116580581080953451,17206753090815768,3300821031464,288999305]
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
theorem rows2 : (List.range (s.q+1)).all (part s 2 w2 cached2) = true := by
  rw [show List.range (s.q+1) = ([0] ++ [1] ++ [2] ++ [3] ++ [4] ++ [5] ++ [6] ++ [7] ++ [8] ++ [9] ++ [10] ++ [11] ++ [12] ++ [13] ++ [14]) by decide +kernel]
  simp only [List.all_append,check2L0,check2L1,check2L2,check2L3,check2L4,check2L5,check2L6,check2L7,check2L8,check2L9,check2L10,check2L11,check2L12,check2L13,check2L14,Bool.and_self]
theorem fineAt2Block0 : List.map (gross (eligible w2) s.q) [0,1] = (kept2.drop 0).take 2 := by decide +kernel
theorem fineAt2Block1 : List.map (gross (eligible w2) s.q) [2,3] = (kept2.drop 2).take 2 := by decide +kernel
theorem fineAt2Block2 : List.map (gross (eligible w2) s.q) [4,5] = (kept2.drop 4).take 2 := by decide +kernel
theorem fineAt2Block3 : List.map (gross (eligible w2) s.q) [6,7] = (kept2.drop 6).take 2 := by decide +kernel
theorem fineAt2Block4 : List.map (gross (eligible w2) s.q) [8,9] = (kept2.drop 8).take 2 := by decide +kernel
theorem fineAt2Block5 : List.map (gross (eligible w2) s.q) [10,11] = (kept2.drop 10).take 2 := by decide +kernel
theorem fineAt2Block6 : List.map (gross (eligible w2) s.q) [12,13] = (kept2.drop 12).take 2 := by decide +kernel
theorem fineAt2Block7 : List.map (gross (eligible w2) s.q) [14] = (kept2.drop 14).take 1 := by decide +kernel
theorem fineAt2 : (List.range (s.q+1)).map (gross (eligible w2) s.q) = kept2 := by
  rw [show List.range (s.q+1) = ([0,1] ++ [2,3] ++ [4,5] ++ [6,7] ++ [8,9] ++ [10,11] ++ [12,13] ++ [14]) by decide +kernel]
  simp only [List.map_append,fineAt2Block0,fineAt2Block1,fineAt2Block2,fineAt2Block3,fineAt2Block4,fineAt2Block5,fineAt2Block6,fineAt2Block7]
  decide +kernel
theorem lowAt2Block0 : List.map (gross (reject w3 r2) s.q) [0,1] = (low2.drop 0).take 2 := by decide +kernel
theorem lowAt2Block1 : List.map (gross (reject w3 r2) s.q) [2,3] = (low2.drop 2).take 2 := by decide +kernel
theorem lowAt2Block2 : List.map (gross (reject w3 r2) s.q) [4,5] = (low2.drop 4).take 2 := by decide +kernel
theorem lowAt2Block3 : List.map (gross (reject w3 r2) s.q) [6,7] = (low2.drop 6).take 2 := by decide +kernel
theorem lowAt2Block4 : List.map (gross (reject w3 r2) s.q) [8,9] = (low2.drop 8).take 2 := by decide +kernel
theorem lowAt2Block5 : List.map (gross (reject w3 r2) s.q) [10,11] = (low2.drop 10).take 2 := by decide +kernel
theorem lowAt2Block6 : List.map (gross (reject w3 r2) s.q) [12,13] = (low2.drop 12).take 2 := by decide +kernel
theorem lowAt2Block7 : List.map (gross (reject w3 r2) s.q) [14] = (low2.drop 14).take 1 := by decide +kernel
theorem lowAt2 : (List.range (s.q+1)).map (gross (reject w3 r2) s.q) = low2 := by
  rw [show List.range (s.q+1) = ([0,1] ++ [2,3] ++ [4,5] ++ [6,7] ++ [8,9] ++ [10,11] ++ [12,13] ++ [14]) by decide +kernel]
  simp only [List.map_append,lowAt2Block0,lowAt2Block1,lowAt2Block2,lowAt2Block3,lowAt2Block4,lowAt2Block5,lowAt2Block6,lowAt2Block7]
  decide +kernel
theorem billAt2Block0 : List.map (bill2) [0,1] = (wild3.drop 0).take 2 := by decide +kernel
theorem billAt2Block1 : List.map (bill2) [2,3] = (wild3.drop 2).take 2 := by decide +kernel
theorem billAt2Block2 : List.map (bill2) [4,5] = (wild3.drop 4).take 2 := by decide +kernel
theorem billAt2Block3 : List.map (bill2) [6,7] = (wild3.drop 6).take 2 := by decide +kernel
theorem billAt2Block4 : List.map (bill2) [8,9] = (wild3.drop 8).take 2 := by decide +kernel
theorem billAt2Block5 : List.map (bill2) [10,11] = (wild3.drop 10).take 2 := by decide +kernel
theorem billAt2Block6 : List.map (bill2) [12,13] = (wild3.drop 12).take 2 := by decide +kernel
theorem billAt2Block7 : List.map (bill2) [14] = (wild3.drop 14).take 1 := by decide +kernel
theorem billAt2 : (List.range (s.q+1)).map (bill2) = wild3 := by
  rw [show List.range (s.q+1) = ([0,1] ++ [2,3] ++ [4,5] ++ [6,7] ++ [8,9] ++ [10,11] ++ [12,13] ++ [14]) by decide +kernel]
  simp only [List.map_append,billAt2Block0,billAt2Block1,billAt2Block2,billAt2Block3,billAt2Block4,billAt2Block5,billAt2Block6,billAt2Block7]
  decide +kernel
theorem h3 : Saved s 3 w3 d3 :=
  pinned (advance h2 (by decide) rows2) fineAt2 lowAt2 billAt2
#print axioms h3
