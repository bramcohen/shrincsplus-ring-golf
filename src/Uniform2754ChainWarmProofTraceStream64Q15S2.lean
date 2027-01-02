import Uniform2754ChainWarmProofTraceStream64Q15S1
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream64Q15
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def cached2Grid : Proposal.Grid := eval% Proposal.stageGrid 64 15 1 84937601335907991607772120 2 cached1Grid
def cached2 : Bank := Proposal.retrieve cached2Grid
def r2 := patch s.q (s.rank 2 w2) cached2
def w3 := clip s.late r2
def kept2 := [27780303233117450231293942102405978883657720921737,3434470101423823830914719026806080096882582628003,102896274622408255003398263753446015756495004782,654300309438458588699716656359212789578634677,2051098373837330482679770753415769709360875,3959730570335170658086835589382642053455,5201074483933822927501601474866225271,4898636668371564125250416399729491,3400245752817678169394863834927,1633796182657278586686064650,0,0,0,0,0,0]
def low2 := [7033958466291993681285348894,7084849334468285152117345456,5403479065166075395101764278,4458483451285115933312948137,4548733534786740126277402345,2657905400928483266108799956,1819284842571854462404408914,1080274150028213561103667529,266846407857120596102603081,2118799310414067015551983,0,0,0,0,0,0]
def wild3 := [108549972071332295131416082087387328,38728221503795108599159323963478071,3150230409177352069684282035464593,267784537243264807465238738160839,39882884328678997082526257015998,5226139511282244847934662436811,490390308136626903601024132980,32690829376154414268471997874,1616664984254029395239964118,35832443663121642470704623,356800328633880227292733,209610569805060202072,88279812501389830,25247086189165,4395656177,351961]
def bill2 := pin s 2 w2 r2 d2 kept2 low2
def d3 := cache bill2 s.q wild3

theorem rows2 : (List.range (s.q+1)).all (part s 2 w2 cached2) = true := by
  rw [show List.range (s.q+1) = ([0] ++ ([1] ++ ([2] ++ ([3] ++ ([4] ++ ([5] ++ ([6] ++ ([7] ++ ([8] ++ ([9] ++ ([10] ++ ([11] ++ ([12] ++ ([13] ++ ([14] ++ ([15])))))))))))))))) by decide +kernel]
  iterate 15 refine allChunk (by decide +kernel) ?_
  decide +kernel
theorem fineAt2 : (List.range (s.q+1)).map (gross (eligible w2) s.q) = kept2 := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12,13] ++ ([14,15])))))))) by decide +kernel]
  iterate 7 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem lowAt2 : (List.range (s.q+1)).map (gross (reject w3 r2) s.q) = low2 := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12,13] ++ ([14,15])))))))) by decide +kernel]
  iterate 7 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem billAt2 : (List.range (s.q+1)).map (bill2) = wild3 := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12,13] ++ ([14,15])))))))) by decide +kernel]
  iterate 7 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem h3 : Saved s 3 w3 d3 :=
  pinned (advance h2 (by decide) rows2) fineAt2 lowAt2 billAt2
#print axioms h3
