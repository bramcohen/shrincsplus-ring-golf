import Uniform2754ChainWarmProofTraceStream16Q13S3
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream16Q13
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def cached4Grid : Proposal.Grid := eval% Proposal.stageGrid 16 13 1 768205702724696430747035 4 cached3Grid
def cached4 : Bank := Proposal.retrieve cached4Grid
def r4 := patch s.q (s.rank 4 w4) cached4
def w5 := clip s.late r4
def kept4 := [251786526576462389055405781826914944949692619,32065589080833184369997341771735771855874729,961887059549878896708115824591235729946441,5512828436580431487233380184221037278122,15120751858842022132567149065447635807,24914175211116680436855386782101763,27201243797035317865002362741871,20637719802336217328163144758,10346700118141500204566815,0,0,0,0,0]
def low4 := [51771753951050231322632944,57332745389688818651358925,57594092736587913497448194,35189909839459275654773819,29291585272673678354921658,16060445047882512815797623,6728009984909758415261413,1724975189125729948674265,10027661302273103323849,3738970203513876177,0,0,0,0]
def wild5 := [1408882727284077197707561012578,294835620262447432190383683497,14013466253915430425963853954,515131703230772631557439216,83954624282936544373361662,23118622618761491167521181,7387255534697619877481572,1767581127930523801263982,11843555810178523713455,48904773896524949838,472087779427303348,169331093962396,36243037088,3508168]
def bill4 := pin s 4 w4 r4 d4 kept4 low4
def d5 := cache bill4 s.q wild5

theorem rows4 : (List.range (s.q+1)).all (part s 4 w4 cached4) = true := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12,13]))))))) by decide +kernel]
  iterate 6 refine allChunk (by decide +kernel) ?_
  decide +kernel
theorem fineAt4 : (List.range (s.q+1)).map (gross (eligible w4) s.q) = kept4 := by
  rw [show List.range (s.q+1) = ([0,1,2,3] ++ ([4,5,6,7] ++ ([8,9,10,11] ++ ([12,13])))) by decide +kernel]
  iterate 3 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem lowAt4 : (List.range (s.q+1)).map (gross (reject w5 r4) s.q) = low4 := by
  rw [show List.range (s.q+1) = ([0,1,2,3] ++ ([4,5,6,7] ++ ([8,9,10,11] ++ ([12,13])))) by decide +kernel]
  iterate 3 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem billAt4 : (List.range (s.q+1)).map (bill4) = wild5 := by
  rw [show List.range (s.q+1) = ([0,1,2,3] ++ ([4,5,6,7] ++ ([8,9,10,11] ++ ([12,13])))) by decide +kernel]
  iterate 3 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem h5 : Saved s 5 w5 d5 :=
  pinned (advance h4 (by decide) rows4) fineAt4 lowAt4 billAt4
#print axioms h5
