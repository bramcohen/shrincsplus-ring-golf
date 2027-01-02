import Uniform2754ChainWarmProofTraceStream64Q19S1
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream64Q19
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def cached2Grid : Proposal.Grid := eval% Proposal.stageGrid 64 19 1719 519285224570545157224967746 2 cached1Grid
def cached2 : Bank := Proposal.retrieve cached2Grid
def r2 := patch s.q (s.rank 2 w2) cached2
def w3 := clip s.late r2
def kept2 := [51167938936681682281131223055325632088636224937853,7040108134482889362728898978453387291662467490023,228236959188704432838077943069673999847911907600,1824641015990921419019927265517561813769819986,7465257750535066808358394396460630630236848,19363862169305486836419620992327138385811,35202579376181986292229862923320101361,47441417493581853263452635782494332,48948439302618184603856861543810,36485481824785388995461133341,0,0,0,0,0,0,0,0,0,0]
def low2 := [47911313940440402156915586635,48278154916934302837095420797,39916454160732809379881558094,40658401718942320814826587698,27611134254473961806522521159,25789590929903757395117030819,12484308948115235906936665021,8382580249714378018043063948,2955439153492851634751398926,52189944761697281874544103,0,0,0,0,0,0,0,0,0,0]
def wild3 := [3484233607523923964624845683390337687,1285638860535968726847236487120948389,109899657650882483236758994871890161,9712380769561079362499928836582340,1442508519020792700413388921716911,188741786425567105582772989897526,17679595805464881863523280294403,1153262758713039265952230090974,51992270269663828333398623608,1285839566648995450057368292,13372755785798179768323331,13824655884270114941562,11402158129617443492,7460497706981839,3825494714520,1505180416,438908,91,2,2]
def bill2 := pin s 2 w2 r2 d2 kept2 low2
def d3 := cache bill2 s.q wild3

theorem rows2 : (List.range (s.q+1)).all (part s 2 w2 cached2) = true := by
  rw [show List.range (s.q+1) = ([0] ++ ([1] ++ ([2] ++ ([3] ++ ([4] ++ ([5] ++ ([6] ++ ([7] ++ ([8] ++ ([9] ++ ([10] ++ ([11] ++ ([12] ++ ([13] ++ ([14] ++ ([15] ++ ([16] ++ ([17] ++ ([18] ++ ([19])))))))))))))))))))) by decide +kernel]
  iterate 19 refine allChunk (by decide +kernel) ?_
  decide +kernel
theorem fineAt2 : (List.range (s.q+1)).map (gross (eligible w2) s.q) = kept2 := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12,13] ++ ([14,15] ++ ([16,17] ++ ([18,19])))))))))) by decide +kernel]
  iterate 9 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem lowAt2 : (List.range (s.q+1)).map (gross (reject w3 r2) s.q) = low2 := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12,13] ++ ([14,15] ++ ([16,17] ++ ([18,19])))))))))) by decide +kernel]
  iterate 9 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem billAt2 : (List.range (s.q+1)).map (bill2) = wild3 := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12,13] ++ ([14,15] ++ ([16,17] ++ ([18,19])))))))))) by decide +kernel]
  iterate 9 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem h3 : Saved s 3 w3 d3 :=
  pinned (advance h2 (by decide) rows2) fineAt2 lowAt2 billAt2
#print axioms h3
