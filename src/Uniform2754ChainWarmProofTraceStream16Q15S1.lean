import Uniform2754ChainWarmProofTraceStream16Q15S0
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream16Q15
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def cached1Grid : Proposal.Grid := eval% Proposal.stageGrid 16 15 1 1615475705646789592847409 1 cached0Grid
def cached1 : Bank := Proposal.retrieve cached1Grid
def r1 := patch s.q (s.rank 1 w1) cached1
def w2 := clip s.late r1
def kept1 := [380876656669927036033126508920907090292846424876745216,64407321475977345000816507957024034162914323639865886,1800381245869979290768483400414500929547940959374445,10142731807725206833406361837248006011877867950127,27751567660612607887692547126662757833397527966,46471832007881098479567962833991179240627447,52833296135036210433076058556778362024068,43073644248809636811868852262777505980,25922427406472398093936439395204493,11294616034595540413946124430176,0,0,0,0,0,0]
def low1 := [4595547511905021860951381,4859308845264137667033132,7938173396435263298964479,12802891709122055530517037,7040822510468097570579709,16226635215694500919891580,11044676307790990203807896,20684557135125273153697883,11050341837706033026866153,3203966062831350865112321,0,0,0,0,0,0]
def wild2 := [28320851150293133888824990251267381374,26035113416867518997605786477124802666,11355372401113261188002886333558886328,3340124805862957360208744103030604540,658167707287981656852318630806345548,88876153638450697618097308446313968,8346756177548997561711476818592178,541028001139887420889753883853331,23149122141581335110756747044299,579536796320028441812346818404,6142694682953018749604221022,3588155194705648134986619,1502658839496119739163,427330898967126532,73984555417346,5890917143]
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
