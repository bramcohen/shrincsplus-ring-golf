import Uniform2754ChainWarmProofTraceStream16Q12S1
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream16Q12
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def cached2Grid : Proposal.Grid := eval% Proposal.stageGrid 16 12 1 590516952251468455727555 2 cached1Grid
def cached2 : Bank := Proposal.retrieve cached2Grid
def r2 := patch s.q (s.rank 2 w2) cached2
def w3 := clip s.late r2
def kept2 := [257180438682754750810904044730836175446895070501199,30266410569328584432337764228747930971825241320413,871039203982601953794599118700113513675441310723,4669303926027274472371913612016798880719341325,11882046546424223980322949418164621298895384,17974158975332986670215236296996325301514,17761404538190554180776725482799298962,11966422377370402117739402981141764,5567249831071261312306264257283,1733218020150845457184370817,0,0,0]
def low2 := [54968912069576984733949,4477502574637693231810416,2248421675492624989115143,3897422502245289604776336,4557441752776259054357199,11675733203961872736518651,10684993365479075933289874,7337995604520179952874592,2205978210829930267130445,320869934159067904769302,0,0,0]
def wild3 := [24173206428463782341714125199644899,10713736351827189645609552536358900,987859648573250686003970955192995,94414602799068586142917269869495,14465761355620182922103867145725,1897530782472967511050683907457,177241999615328550218548133579,11452008577660032684690234295,489333683832196393913470814,12406527653306964260006016,125454022476795512220734,30285390146737912161,3270058595770275]
def bill2 := pin s 2 w2 r2 d2 kept2 low2
def d3 := cache bill2 s.q wild3

theorem rows2 : (List.range (s.q+1)).all (part s 2 w2 cached2) = true := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12]))))))) by decide +kernel]
  iterate 6 refine allChunk (by decide +kernel) ?_
  decide +kernel
theorem fineAt2 : (List.range (s.q+1)).map (gross (eligible w2) s.q) = kept2 := by
  rw [show List.range (s.q+1) = ([0,1,2,3] ++ ([4,5,6,7] ++ ([8,9,10,11] ++ ([12])))) by decide +kernel]
  iterate 3 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem lowAt2 : (List.range (s.q+1)).map (gross (reject w3 r2) s.q) = low2 := by
  rw [show List.range (s.q+1) = ([0,1,2,3] ++ ([4,5,6,7] ++ ([8,9,10,11] ++ ([12])))) by decide +kernel]
  iterate 3 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem billAt2 : (List.range (s.q+1)).map (bill2) = wild3 := by
  rw [show List.range (s.q+1) = ([0,1,2,3] ++ ([4,5,6,7] ++ ([8,9,10,11] ++ ([12])))) by decide +kernel]
  iterate 3 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem h3 : Saved s 3 w3 d3 :=
  pinned (advance h2 (by decide) rows2) fineAt2 lowAt2 billAt2
#print axioms h3
