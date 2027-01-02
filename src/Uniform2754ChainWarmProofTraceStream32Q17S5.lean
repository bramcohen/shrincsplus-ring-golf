import Uniform2754ChainWarmProofTraceStream32Q17S4
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream32Q17
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def cached5Grid : Proposal.Grid := eval% Proposal.stageGrid 32 17 1 6049611941341120408428180 5 cached4Grid
def cached5 : Bank := Proposal.retrieve cached5Grid
def r5 := patch s.q (s.rank 5 w5) cached5
def w6 := clip s.late r5
def kept5 := [161018630782143927006624985627140173064886,22553934739236177315169983445864358099395,728086737950497775248948104324626207752,5405457451128908954109508147360306560,20137371001654404083731747298502638,46862275278807655372747381162202,75272738599075761167230253063,73568564113815349982833793,0,0,0,0,0,0,0,0,0,0]
def low5 := [404067073177364494453635710,361848499127708343067533377,453487111780804294635696145,247401488537981491087876483,207645282233680177089407306,83871316034989972423443807,15955065831669548565859805,93027710889085437731702,82269331836612807781,53217481214584870,0,0,0,0,0,0,0,0]
def wild6 := [65788356890538002159546379128,14039540979942251158623789042,1091232915217037126097149682,264484947915182520472543073,209038917432820542289535826,84042635791631748865790301,15970994576534316031844769,94058152400708701997610,126330214688452668110,1157599172263179946,11832543674260211,9630299706612,6025288664,2846333,984,2,2,2]
def bill5 := pin s 5 w5 r5 d5 kept5 low5
def d6 := cache bill5 s.q wild6

theorem rows5 : (List.range (s.q+1)).all (part s 5 w5 cached5) = true := by
  rw [show List.range (s.q+1) = ([0] ++ ([1] ++ ([2] ++ ([3] ++ ([4] ++ ([5] ++ ([6] ++ ([7] ++ ([8] ++ ([9] ++ ([10] ++ ([11] ++ ([12] ++ ([13] ++ ([14] ++ ([15] ++ ([16] ++ ([17])))))))))))))))))) by decide +kernel]
  iterate 17 refine allChunk (by decide +kernel) ?_
  decide +kernel
theorem fineAt5 : (List.range (s.q+1)).map (gross (eligible w5) s.q) = kept5 := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12,13] ++ ([14,15] ++ ([16,17]))))))))) by decide +kernel]
  iterate 8 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem lowAt5 : (List.range (s.q+1)).map (gross (reject w6 r5) s.q) = low5 := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12,13] ++ ([14,15] ++ ([16,17]))))))))) by decide +kernel]
  iterate 8 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem billAt5 : (List.range (s.q+1)).map (bill5) = wild6 := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12,13] ++ ([14,15] ++ ([16,17]))))))))) by decide +kernel]
  iterate 8 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem h6 : Saved s 6 w6 d6 :=
  pinned (advance h5 (by decide) rows5) fineAt5 lowAt5 billAt5
#print axioms h6
