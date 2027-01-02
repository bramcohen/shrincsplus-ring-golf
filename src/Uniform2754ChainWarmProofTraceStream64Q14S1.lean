import Uniform2754ChainWarmProofTraceStream64Q14S0
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream64Q14
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def cached1Grid : Proposal.Grid := eval% Proposal.stageGrid 64 14 1 62889912767650867644102414 1 cached0Grid
def cached1 : Bank := Proposal.retrieve cached1Grid
def r1 := patch s.q (s.rank 1 w1) cached1
def w2 := clip s.late r1
def kept1 := [24364831715088999129204579621675181159915459475498482,3359632357875641918864353573593489833154796370315445,82550940455708755477101224972082950997490364755015,445380434427935028877805219134748445645132119955,1187436566889538862239287308709678223346615046,1942741200378788115541952566435967353522844,2147239622792320359672207267837766168279,1684173481328690710746988781501202361,960234623505353500510523983800114,390832640932784978590587904070,0,0,0,0,0]
def low1 := [1071640160698612780149982024,882446501678618952476061339,1010655566558570068224416767,1160382708810898029781445997,1732540072883999460006217980,941722220909566746690721529,997450115052056366741678834,437858115279234336793645928,322670959290470449323819914,69646261146376814476291648,0,0,0,0,0]
def wild2 := [3594896061196052025913649438729421932,1930702808211834281464234198491256773,334102556599539646350978489168915364,68383963882496900519870957172537874,12759529996485699609955775804595168,1712018896627991011093010346374860,160541373539570723739534604023274,10392314806074885476278616070969,444141175110822333723108061015,11147849252255696273515121521,116538647843571701735964789,54792961764336321017907,17311080398205362916,3300615326769221,287289462267]
def bill1 := pin s 1 w1 r1 d1 kept1 low1
def d2 := cache bill1 s.q wild2

theorem rows1 : (List.range (s.q+1)).all (part s 1 w1 cached1) = true := by
  rw [show List.range (s.q+1) = ([0] ++ ([1] ++ ([2] ++ ([3] ++ ([4] ++ ([5] ++ ([6] ++ ([7] ++ ([8] ++ ([9] ++ ([10] ++ ([11] ++ ([12] ++ ([13] ++ ([14]))))))))))))))) by decide +kernel]
  iterate 14 refine allChunk (by decide +kernel) ?_
  decide +kernel
theorem fineAt1 : (List.range (s.q+1)).map (gross (eligible w1) s.q) = kept1 := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12,13] ++ ([14])))))))) by decide +kernel]
  iterate 7 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem lowAt1 : (List.range (s.q+1)).map (gross (reject w2 r1) s.q) = low1 := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12,13] ++ ([14])))))))) by decide +kernel]
  iterate 7 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem billAt1 : (List.range (s.q+1)).map (bill1) = wild2 := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12,13] ++ ([14])))))))) by decide +kernel]
  iterate 7 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem h2 : Saved s 2 w2 d2 :=
  pinned (advance h1 (by decide) rows1) fineAt1 lowAt1 billAt1
#print axioms h2
