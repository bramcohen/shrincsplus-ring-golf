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

theorem rows2 : (List.range (s.q+1)).all (part s 2 w2 cached2) = true := by
  rw [show List.range (s.q+1) = ([0] ++ ([1] ++ ([2] ++ ([3] ++ ([4] ++ ([5] ++ ([6] ++ ([7] ++ ([8] ++ ([9] ++ ([10] ++ ([11] ++ ([12] ++ ([13] ++ ([14]))))))))))))))) by decide +kernel]
  iterate 14 refine allChunk (by decide +kernel) ?_
  decide +kernel
theorem fineAt2 : (List.range (s.q+1)).map (gross (eligible w2) s.q) = kept2 := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12,13] ++ ([14])))))))) by decide +kernel]
  iterate 7 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem lowAt2 : (List.range (s.q+1)).map (gross (reject w3 r2) s.q) = low2 := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12,13] ++ ([14])))))))) by decide +kernel]
  iterate 7 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem billAt2 : (List.range (s.q+1)).map (bill2) = wild3 := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12,13] ++ ([14])))))))) by decide +kernel]
  iterate 7 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem h3 : Saved s 3 w3 d3 :=
  pinned (advance h2 (by decide) rows2) fineAt2 lowAt2 billAt2
#print axioms h3
