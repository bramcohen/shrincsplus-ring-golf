import Uniform2754ChainWarmProofTraceStream32Q13S1
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream32Q13
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def cached2Grid : Proposal.Grid := eval% Proposal.stageGrid 32 13 1 1550109641706555465193274 2 cached1Grid
def cached2 : Bank := Proposal.retrieve cached2Grid
def r2 := patch s.q (s.rank 2 w2) cached2
def w3 := clip s.late r2
def kept2 := [73322842538230743320718315571810783074778640962667,8672365412163234040585995953347497230133011301995,251147186156763402646000843244113150634007687989,1410883394122672109467988231373791132425816438,3812874993213592385011215252443501163558665,6209155533261266091058637314659081551990,6714441516872623793198362163799148621,5055957072454709706428618291393367,2704729373848304536172200639713,1001201770895633578891199306,0,0,0,0]
def low2 := [50958298830303923562053813,64440122204204515985949358,70303346010467994251079623,70328476337322212029318873,76065660006731429931060035,41787599882802574669560075,31521360988542142423606392,19422891268577721712571578,6895757757244787100904896,1170161548444342806620692,0,0,0,0]
def wild3 := [25815499110983271788137819395224995,10934786764587867190081810253775849,987589012112465203024982840925906,92363130701890700562840316174485,14052924397881785066295129039514,1842994077968330048010986990498,172285164865502536527330696413,11152368396751745016731097874,481401404751942174223679659,12973109271519178161433501,123350489327246679286560,44183313816542903001,9444490153284790,913043956574]
def bill2 := pin s 2 w2 r2 d2 kept2 low2
def d3 := cache bill2 s.q wild3

theorem rows2 : (List.range (s.q+1)).all (part s 2 w2 cached2) = true := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12,13]))))))) by decide +kernel]
  iterate 6 refine allChunk (by decide +kernel) ?_
  decide +kernel
theorem fineAt2 : (List.range (s.q+1)).map (gross (eligible w2) s.q) = kept2 := by
  rw [show List.range (s.q+1) = ([0,1,2,3] ++ ([4,5,6,7] ++ ([8,9,10,11] ++ ([12,13])))) by decide +kernel]
  iterate 3 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem lowAt2 : (List.range (s.q+1)).map (gross (reject w3 r2) s.q) = low2 := by
  rw [show List.range (s.q+1) = ([0,1,2,3] ++ ([4,5,6,7] ++ ([8,9,10,11] ++ ([12,13])))) by decide +kernel]
  iterate 3 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem billAt2 : (List.range (s.q+1)).map (bill2) = wild3 := by
  rw [show List.range (s.q+1) = ([0,1,2,3] ++ ([4,5,6,7] ++ ([8,9,10,11] ++ ([12,13])))) by decide +kernel]
  iterate 3 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem h3 : Saved s 3 w3 d3 :=
  pinned (advance h2 (by decide) rows2) fineAt2 lowAt2 billAt2
#print axioms h3
