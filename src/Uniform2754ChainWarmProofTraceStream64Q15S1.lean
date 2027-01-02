import Uniform2754ChainWarmProofTraceStream64Q15S0
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream64Q15
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def cached1Grid : Proposal.Grid := eval% Proposal.stageGrid 64 15 1 84937601335907991607772120 1 cached0Grid
def cached1 : Bank := Proposal.retrieve cached1Grid
def r1 := patch s.q (s.rank 1 w1) cached1
def w2 := clip s.late r1
def kept1 := [27911272291188518103898693818452660565783311016831707,3937939120952791019610843628547348849108546162527081,99743615778926042407259668729461134941558646337377,577498662252485623840380554536096416253130970032,1671385104496752782193236631091354018607973567,2998086465147002250625767654270958706452279,3672825727619373474365013832057742053828,3234523255651675264101723430821767720,2103901012460734422857343780410092,992677844425386722473285387159,0,0,0,0,0,0]
def low1 := [2191931683705403809399720419,2659061986463825143729721122,3371857647012823719993979145,3090212546719530863612734971,2068771057030072826034974194,2320581080995014086535903380,1255520296719368074436999562,813296259478667141191060172,551858915582875098983166753,67336762532182117231402196,0,0,0,0,0,0]
def wild2 := [10431138410405351212887282319918688389,5628534539075864497051344339748487043,988332045213812588381407883572059911,203683825180073495367707730497396898,38037569023454028944198816070002688,5105494582550020153796496715875873,478915829276077649000579571388863,31013854002467075983487712644411,1326067142138241201605846750349,33213958130954766282481422214,350826980303733293949775246,204776028503564327252039,85714060398079827298,24368946198624352,4218719349286,335944165]
def bill1 := pin s 1 w1 r1 d1 kept1 low1
def d2 := cache bill1 s.q wild2

theorem rows1 : (List.range (s.q+1)).all (part s 1 w1 cached1) = true := by
  rw [show List.range (s.q+1) = ([0] ++ ([1] ++ ([2] ++ ([3] ++ ([4] ++ ([5] ++ ([6] ++ ([7] ++ ([8] ++ ([9] ++ ([10] ++ ([11] ++ ([12] ++ ([13] ++ ([14] ++ ([15])))))))))))))))) by decide +kernel]
  iterate 15 refine allChunk (by decide +kernel) ?_
  decide +kernel
theorem fineAt1 : (List.range (s.q+1)).map (gross (eligible w1) s.q) = kept1 := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12,13] ++ ([14,15])))))))) by decide +kernel]
  iterate 7 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem lowAt1 : (List.range (s.q+1)).map (gross (reject w2 r1) s.q) = low1 := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12,13] ++ ([14,15])))))))) by decide +kernel]
  iterate 7 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem billAt1 : (List.range (s.q+1)).map (bill1) = wild2 := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12,13] ++ ([14,15])))))))) by decide +kernel]
  iterate 7 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem h2 : Saved s 2 w2 d2 :=
  pinned (advance h1 (by decide) rows1) fineAt1 lowAt1 billAt1
#print axioms h2
