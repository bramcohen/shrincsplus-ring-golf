import Uniform2754ChainWarmProofTraceStream32Q17S0
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream32Q17
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def cached1Grid : Proposal.Grid := eval% Proposal.stageGrid 32 17 1 6049611941341120408428180 1 cached0Grid
def cached1 : Bank := Proposal.retrieve cached1Grid
def r1 := patch s.q (s.rank 1 w1) cached1
def w2 := clip s.late r1
def kept1 := [128871200258893109762539079176694970392759624912895663,20083271593713310775816955113868731069746467534590083,557369664231882732014011641312563022283261855887904,3637303155026695533075268419656689833367794344587,11998488045570209029374922142325979247932694994,24829204322894494336446235651763434061180644,35604908124919832231731224929786087158925,37364969181258419376391887800201343960,29602157645385466484669949977911045,17342892922566602137491011846085,0,0,0,0,0,0,0,0]
def low1 := [140603323933104306517171848,167790281952277515957063246,161032729008164926847016104,213556592341910819244392194,219705823274456235902359215,174051251169595733095325675,112356923075732704962547136,107454548720395392094541581,44820872199081727038560539,13262526751055619447189053,0,0,0,0,0,0,0,0]
def wild2 := [68071538830651905018755432862115929318,51173632907765229081444696656644464283,17703911610994311724578700945593390313,4909247534514202235789259953719328220,959833563635675273055205503927751648,129544459877161471867151730853547981,12167553591034290203423338193448663,788824898240759079644556215864255,33776766235018813174981571502660,847972421368602081676306654597,9087917082654110728768822081,7342276775324473149191454,4561105133869648383155,2139749945487754936,733920180646824,173777602106,25403377,1730]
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
