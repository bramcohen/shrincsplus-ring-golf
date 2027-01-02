import Uniform2754ChainWarmProofTraceStream64Q18S0
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream64Q18
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def cached1Grid : Proposal.Grid := eval% Proposal.stageGrid 64 18 16 303546076560533031818327804 1 cached0Grid
def cached1 : Bank := Proposal.retrieve cached1Grid
def r1 := patch s.q (s.rank 1 w1) cached1
def w2 := clip s.late r1
def kept1 := [40194120069900159861193356546244679889758717828535447,6035217753699603441375618895211268576199096089215286,165701868417199591247386451121250444467601604910324,1150179325094388436947937498123290516779411755908,4103936539063350271531776762615045682996436323,9282968185166319742054075852692576473926759,14681888438854009838989955056108871681749,17144807445597194573616446337130138683,15254908115163640540183607325389885,10088609520139503525924970038622,0,0,0,0,0,0,0,0,0]
def low1 := [16605210669143791638716850045,16543120125098185719980328508,16407745993563513854682021767,13110140186160065348089342427,9387227707330889212593075332,9208377867727517480441109072,6573995339706074665655999695,4666815750388065988680935068,2163811033242963475975890495,352711916819841346800575884,0,0,0,0,0,0,0,0,0]
def wild2 := [143293959331882621630855463192627162266,78341521205468959719333227389062155419,14312199395119537366198946309077412703,3001685926855241673768655081357360350,561703636923630144866170812282455448,75459436832279649973323291423255781,7084783720930332666937228916917306,459319077322270569928676820403906,19676119391119948483238687922291,494933143222238770868209903273,5329214867598654602771752140,4892774594800273245385668,3527497527325653685409,1976220730994327688,843483088687152,265179647738,57920324,7855,2]
def bill1 := pin s 1 w1 r1 d1 kept1 low1
def d2 := cache bill1 s.q wild2

theorem rows1 : (List.range (s.q+1)).all (part s 1 w1 cached1) = true := by
  rw [show List.range (s.q+1) = ([0] ++ ([1] ++ ([2] ++ ([3] ++ ([4] ++ ([5] ++ ([6] ++ ([7] ++ ([8] ++ ([9] ++ ([10] ++ ([11] ++ ([12] ++ ([13] ++ ([14] ++ ([15] ++ ([16] ++ ([17] ++ ([18]))))))))))))))))))) by decide +kernel]
  iterate 18 refine allChunk (by decide +kernel) ?_
  decide +kernel
theorem fineAt1 : (List.range (s.q+1)).map (gross (eligible w1) s.q) = kept1 := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12,13] ++ ([14,15] ++ ([16,17] ++ ([18])))))))))) by decide +kernel]
  iterate 9 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem lowAt1 : (List.range (s.q+1)).map (gross (reject w2 r1) s.q) = low1 := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12,13] ++ ([14,15] ++ ([16,17] ++ ([18])))))))))) by decide +kernel]
  iterate 9 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem billAt1 : (List.range (s.q+1)).map (bill1) = wild2 := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12,13] ++ ([14,15] ++ ([16,17] ++ ([18])))))))))) by decide +kernel]
  iterate 9 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem h2 : Saved s 2 w2 d2 :=
  pinned (advance h1 (by decide) rows1) fineAt1 lowAt1 billAt1
#print axioms h2
