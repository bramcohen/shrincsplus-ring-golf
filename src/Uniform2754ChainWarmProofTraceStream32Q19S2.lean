import Uniform2754ChainWarmProofTraceStream32Q19S1
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream32Q19
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def cached2Grid : Proposal.Grid := eval% Proposal.stageGrid 32 19 1 17101809867907415414443072 2 cached1Grid
def cached2 : Bank := Proposal.retrieve cached2Grid
def r2 := patch s.q (s.rank 2 w2) cached2
def w3 := clip s.late r2
def kept2 := [197282025988826471671561240368044999793700635202301,27498509327987912309323569223368524334780647429303,899682323609831902727797513628723527463242732220,7330313947976448906024100535635599729376220348,30610509102230321483323995445731626097240699,81080014723359709211978505562996870605257,150550306255976906247222348607816338033,207246064951485381134904549447527932,218425885121996217352485526210227,169891186222974068642698930025,0,0,0,0,0,0,0,0,0,0]
def low2 := [1604733065584085594044214732,1554222559572718164531177535,1490461427367643469860505577,1367797218618834777788427724,949289330554932572594782406,849294856542925702696293620,497127481260329751386162958,393048199466727750794294583,159410983385979138554326641,18109030393374816591959275,0,0,0,0,0,0,0,0,0,0]
def wild3 := [8825275474739850019337638507928522853,3856926525778809223939081320168391812,374574159809686815506428454229550357,37341558402427957095706293671508391,5694490850754292857152674297115297,746247912513941150600700691121683,69860522450358355946874283265872,4527077815506933660779405369721,194018210355022250607521285694,4894337672889339735132066455,52856919653084098495628780,54690317122284676868114,45145731476116968476,29564440530485016,15172623102840,5974918536,1743756,357,2,2]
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
