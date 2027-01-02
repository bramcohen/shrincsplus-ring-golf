import Uniform2754ChainWarmProofTraceStream16Q11S3
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream16Q11
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def cached4Grid : Proposal.Grid := eval% Proposal.stageGrid 16 11 1 491755605038913306535770 4 cached3Grid
def cached4 : Bank := Proposal.retrieve cached4Grid
def r4 := patch s.q (s.rank 4 w4) cached4
def w5 := clip s.late r4
def kept4 := [135684881449051203345040374173247800056412394,16313576950214174235934956872305577110922544,468786401444828079825968612221390033945413,2263004591761959966653907955048676204833,5050141992421105920934524776312778895,6552475774076331848297429796172555,5419368770232414579297155075671,2959989729897564165481465957,860216182661957592527825,0,0,0]
def low4 := [23475289252235196064888312,23567929745737778173892106,20686958134973721504003818,16201543424993849312019198,13497893072585147489923686,6211947830964420467581168,3584255009010291011809864,650275690894486074254051,889487693248271801536,202892813745425367,0,0]
def wild5 := [49029699359044326506188936393,9812741692790233478583873767,466347519743605453939056776,30976694175555207228791099,15213611579384949917113667,6433767867623682791304069,3604950452437867785730102,651611517042395713120880,946305161615251280840,1609952815366654045,14514555895057246,1769635639140]
def bill4 := pin s 4 w4 r4 d4 kept4 low4
def d5 := cache bill4 s.q wild5

theorem rows4 : (List.range (s.q+1)).all (part s 4 w4 cached4) = true := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11])))))) by decide +kernel]
  iterate 5 refine allChunk (by decide +kernel) ?_
  decide +kernel
theorem fineAt4 : (List.range (s.q+1)).map (gross (eligible w4) s.q) = kept4 := by
  rw [show List.range (s.q+1) = ([0,1,2,3] ++ ([4,5,6,7] ++ ([8,9,10,11]))) by decide +kernel]
  iterate 2 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem lowAt4 : (List.range (s.q+1)).map (gross (reject w5 r4) s.q) = low4 := by
  rw [show List.range (s.q+1) = ([0,1,2,3] ++ ([4,5,6,7] ++ ([8,9,10,11]))) by decide +kernel]
  iterate 2 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem billAt4 : (List.range (s.q+1)).map (bill4) = wild5 := by
  rw [show List.range (s.q+1) = ([0,1,2,3] ++ ([4,5,6,7] ++ ([8,9,10,11]))) by decide +kernel]
  iterate 2 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem h5 : Saved s 5 w5 d5 :=
  pinned (advance h4 (by decide) rows4) fineAt4 lowAt4 billAt4
#print axioms h5
