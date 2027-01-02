import Uniform2754ChainWarmProofTraceStream32Q19S3
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream32Q19
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def cached4Grid : Proposal.Grid := eval% Proposal.stageGrid 32 19 1 17101809867907415414443072 4 cached3Grid
def cached4 : Bank := Proposal.retrieve cached4Grid
def r4 := patch s.q (s.rank 4 w4) cached4
def w5 := clip s.late r4
def kept4 := [238971900649790216671004659037642257034538886,34962967869702802109578078661789270068724893,1167222514456223222486725009753437612829258,9585479907567933200842476947203375377714,40182460620997321955270023192901421767,106594328427873071953516103826291494,197905243821494817404924878816741,271808302754715414905933979867,236257297528303284373509207,0,0,0,0,0,0,0,0,0,0,0]
def low4 := [1539490750879469389930534525,1853041219567862463747904126,1652915155481908358006135254,983623121067312755646343373,982297966917375134871394933,675673735592849746379537923,304275259088063398700227977,45782450120375724309448280,327400721969741483831660,254461381655727442777,0,0,0,0,0,0,0,0,0,0]
def wild5 := [161001620652534417137765196007246,37548849554319610086389682030119,1961969907372231813579067292324,73052968838620160655485993552,8558165007668014535306139223,1641642450273854175902720463,394592034813895726447302034,51635042759741982604989307,578080860240794722921249,6560901205949910952166,68379036835228291712,70795922638929150,58475429093587,38315072160,19673879,7753,4,2,2,2]
def bill4 := pin s 4 w4 r4 d4 kept4 low4
def d5 := cache bill4 s.q wild5

theorem rows4 : (List.range (s.q+1)).all (part s 4 w4 cached4) = true := by
  rw [show List.range (s.q+1) = ([0] ++ ([1] ++ ([2] ++ ([3] ++ ([4] ++ ([5] ++ ([6] ++ ([7] ++ ([8] ++ ([9] ++ ([10] ++ ([11] ++ ([12] ++ ([13] ++ ([14] ++ ([15] ++ ([16] ++ ([17] ++ ([18] ++ ([19])))))))))))))))))))) by decide +kernel]
  iterate 19 refine allChunk (by decide +kernel) ?_
  decide +kernel
theorem fineAt4 : (List.range (s.q+1)).map (gross (eligible w4) s.q) = kept4 := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12,13] ++ ([14,15] ++ ([16,17] ++ ([18,19])))))))))) by decide +kernel]
  iterate 9 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem lowAt4 : (List.range (s.q+1)).map (gross (reject w5 r4) s.q) = low4 := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12,13] ++ ([14,15] ++ ([16,17] ++ ([18,19])))))))))) by decide +kernel]
  iterate 9 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem billAt4 : (List.range (s.q+1)).map (bill4) = wild5 := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12,13] ++ ([14,15] ++ ([16,17] ++ ([18,19])))))))))) by decide +kernel]
  iterate 9 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem h5 : Saved s 5 w5 d5 :=
  pinned (advance h4 (by decide) rows4) fineAt4 lowAt4 billAt4
#print axioms h5
