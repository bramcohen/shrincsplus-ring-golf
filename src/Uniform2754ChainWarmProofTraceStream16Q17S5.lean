import Uniform2754ChainWarmProofTraceStream16Q17S4
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream16Q17
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def cached5Grid : Proposal.Grid := eval% Proposal.stageGrid 16 17 1 4400205352908925007059617 5 cached4Grid
def cached5 : Bank := Proposal.retrieve cached5Grid
def r5 := patch s.q (s.rank 5 w5) cached5
def w6 := clip s.late r5
def kept5 := [749853265702536249950185204033380509997992,105146558907711403711416859898023232851684,3396555103283449300040847875700242849434,25246367561612163532958842849189450149,94166171261861487842927387660075317,219401464987207614236039232306284,353111076943545421647353529072,387665572748790451945512407,0,0,0,0,0,0,0,0,0,0]
def low5 := [387182895574912742387968066,384362342174705161198960650,244355738818579961119998849,260919257781549581523744886,135070280342586363169265121,88169205821770758155997745,33174043193393826460815472,435251926420761831975872,385129956972938588255,249259383445909185,0,0,0,0,0,0,0,0]
def wild6 := [292252224220419184033373484568,61431878666947923618837660637,3072628108151060619215141256,336011311512056891106445094,141429511758599583795280829,88965135987301565740534936,33248313199043081509423083,440059443396171620955534,590712881660928514360,5402179136373733785,55209231899729902,44936372677271,28116449140,13282887,4589,3,2,2]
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
