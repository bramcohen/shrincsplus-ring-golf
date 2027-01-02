import Uniform2754ChainWarmProofTraceStream16Q15S2
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream16Q15
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def cached3Grid : Proposal.Grid := eval% Proposal.stageGrid 16 15 1 1615475705646789592847409 3 cached2Grid
def cached3 : Bank := Proposal.retrieve cached3Grid
def r3 := patch s.q (s.rank 3 w3) cached3
def w4 := clip s.late r3
def kept3 := [438822320694755787036053807394241324030994427446,59468412221825244809082738887083774583610219062,1874654908964088722680232690352347108215716374,13019204067942853991489804777342019775347396,44679600590722170553290692339334581158714,94407937793431394895207435896401872130,135628154952402180194690158818893526,139603022833911749260810613732124,105799334280777054661743442237,55474789480831117382180841,0,0,0,0,0,0]
def low3 := [147152610530022633107528658,143257529297938906125055100,115238728814894698320040297,79182409038158309184132835,93691822805937811520903287,51962793202394456000596314,47099763370877266350986091,21695873157640664816939723,3769900178885024608711897,37134738295377430589889,0,0,0,0,0,0]
def wild4 := [6163710432825960590096240478812359,1645399200457555905119917760647509,99091387740703690827252984370413,5550283804306274978987418057641,745084265899842261940387566651,97012264118581507247089034163,9107927183735038469972319496,607562144589264925125844795,28767713738707002378830602,660888140531640572679898,6599026099962905877254,3894050040204452781,1647276178384581,473171524912,82741070,6655]
def bill3 := pin s 3 w3 r3 d3 kept3 low3
def d4 := cache bill3 s.q wild4

theorem rows3 : (List.range (s.q+1)).all (part s 3 w3 cached3) = true := by
  rw [show List.range (s.q+1) = ([0] ++ ([1] ++ ([2] ++ ([3] ++ ([4] ++ ([5] ++ ([6] ++ ([7] ++ ([8] ++ ([9] ++ ([10] ++ ([11] ++ ([12] ++ ([13] ++ ([14] ++ ([15])))))))))))))))) by decide +kernel]
  iterate 15 refine allChunk (by decide +kernel) ?_
  decide +kernel
theorem fineAt3 : (List.range (s.q+1)).map (gross (eligible w3) s.q) = kept3 := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12,13] ++ ([14,15])))))))) by decide +kernel]
  iterate 7 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem lowAt3 : (List.range (s.q+1)).map (gross (reject w4 r3) s.q) = low3 := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12,13] ++ ([14,15])))))))) by decide +kernel]
  iterate 7 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem billAt3 : (List.range (s.q+1)).map (bill3) = wild4 := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12,13] ++ ([14,15])))))))) by decide +kernel]
  iterate 7 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem h4 : Saved s 4 w4 d4 :=
  pinned (advance h3 (by decide) rows3) fineAt3 lowAt3 billAt3
#print axioms h4
