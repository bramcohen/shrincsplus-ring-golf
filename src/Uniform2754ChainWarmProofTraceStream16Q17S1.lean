import Uniform2754ChainWarmProofTraceStream16Q17S0
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream16Q17
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def cached1Grid : Proposal.Grid := eval% Proposal.stageGrid 16 17 1 4400205352908925007059617 1 cached0Grid
def cached1 : Bank := Proposal.retrieve cached1Grid
def r1 := patch s.q (s.rank 1 w1) cached1
def w2 := clip s.late r1
def kept1 := [496204487900906560108088414098124429397567205103017066,87618662075699919771745114312648060614171962506974608,2562368363585715825430210901246392405455738829490579,16283002044843395646592795017480895926123757089314,51320093835756570778678503407874559363705498540,100686363883203944771742645476547619759219227,136477876455869206778710436854535197704981,135305458965058378067637113106978294145,101326330893873201920255946289534958,55954623432992504098035774045108,0,0,0,0,0,0,0,0]
def low1 := [36815414087960698635437736,44214661027251364871259422,45330693574972745161450931,68198159025518329685974188,77422351877428447168608301,69950191807755683539347807,106613176993344420725286853,68841341323375019319802987,36396387018313877112522371,6140735518186271062991369,0,0,0,0,0,0,0,0]
def wild2 := [179444324848897948385708419268886890552,167346381248082682738870924427862093123,73937194272737463934172226704554956796,21816665697588630741984100461834918560,4303971218091800735754803682848659679,581679363184605625911110612120098456,54667906367772105557317543448199542,3546566611009901707212616030900084,151984699929818731616272798362631,3818867554417259736572463499905,40968645554907761041700526127,33100346008456498754299548,20560079656359432982494,9643086761722878081,3306369946197953,782531936869,114331408,7776]
def bill1 := pin s 1 w1 r1 d1 kept1 low1
def d2 := cache bill1 s.q wild2

theorem rows1 : (List.range (s.q+1)).all (part s 1 w1 cached1) = true := by
  rw [show List.range (s.q+1) = ([0] ++ ([1] ++ ([2] ++ ([3] ++ ([4] ++ ([5] ++ ([6] ++ ([7] ++ ([8] ++ ([9] ++ ([10] ++ ([11] ++ ([12] ++ ([13] ++ ([14] ++ ([15] ++ ([16] ++ ([17])))))))))))))))))) by decide +kernel]
  iterate 17 refine allChunk (by decide +kernel) ?_
  decide +kernel
theorem fineAt1 : (List.range (s.q+1)).map (gross (eligible w1) s.q) = kept1 := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12,13] ++ ([14,15] ++ ([16,17]))))))))) by decide +kernel]
  iterate 8 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem lowAt1 : (List.range (s.q+1)).map (gross (reject w2 r1) s.q) = low1 := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12,13] ++ ([14,15] ++ ([16,17]))))))))) by decide +kernel]
  iterate 8 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem billAt1 : (List.range (s.q+1)).map (bill1) = wild2 := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12,13] ++ ([14,15] ++ ([16,17]))))))))) by decide +kernel]
  iterate 8 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem h2 : Saved s 2 w2 d2 :=
  pinned (advance h1 (by decide) rows1) fineAt1 lowAt1 billAt1
#print axioms h2
