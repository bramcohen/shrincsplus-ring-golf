import Uniform2754ChainWarmProofTraceStream64Q19S3
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream64Q19
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def cached4Grid : Proposal.Grid := eval% Proposal.stageGrid 64 19 1719 519285224570545157224967746 4 cached3Grid
def cached4 : Bank := Proposal.retrieve cached4Grid
def r4 := patch s.q (s.rank 4 w4) cached4
def w5 := clip s.late r4
def kept4 := [60267597887707259561439201980684329043958734,8798250848312050031775741053737202618233942,293374830656154394389692520997200602500650,2405582174526769550148691533158386942098,10069270360439599144642462939027315287,26672872311886626151504559496141407,49440514873216242319316225615624,64840426095296634403954095080,0,0,0,0,0,0,0,0,0,0,0,0]
def low4 := [43892463103980306997082333609,49885385156890522498531102662,41309230561203675631948990893,26153425131552352934682562700,20532806403711206480673022584,11544227677697942399197551314,3622309687310774970330417491,77844934083524797761188935,82035930379396200805310,63728237225348194197,0,0,0,0,0,0,0,0,0,0]
def wild5 := [47326058239535406585087630176188,10875070721628054443655489820415,595087173133221244602083565492,45269937534444239046801516293,22448989498720571401852749847,11787175702301558576782086614,3645010427564112501394910394,79315799509223964142724174,145035598563575297584584,1648638671272188434145,17184667810122403544,17790686248106233,14693484376714,9626945128,4942844,1949,2,2,2,2]
def bill4 := pin s 4 w4 r4 d4 kept4 low4
def d5 := cache bill4 s.q wild5

theorem rows4 : (List.range (s.q+1)).all (part s 4 w4 cached4) = true := by
  rw [show List.range (s.q+1) = ([0] ++ ([1] ++ ([2] ++ ([3] ++ ([4] ++ ([5] ++ ([6] ++ ([7] ++ ([8] ++ ([9] ++ ([10] ++ ([11] ++ ([12] ++ ([13] ++ ([14] ++ ([15] ++ ([16] ++ ([17] ++ ([18] ++ ([19])))))))))))))))))))) by decide +kernel]
  iterate 19 refine allChunk (by decide +kernel) ?_
  decide +kernel
theorem fineAt4 : (List.range (s.q+1)).map (gross (eligible w4) s.q) = kept4 := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12,13] ++ ([14,15] ++ ([16,17] ++ ([18,19])))))))))) by decide +kernel]
  iterate 9 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem lowAt4 : (List.range (s.q+1)).map (gross (reject w5 r4) s.q) = low4 := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12,13] ++ ([14,15] ++ ([16,17] ++ ([18,19])))))))))) by decide +kernel]
  iterate 9 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem billAt4 : (List.range (s.q+1)).map (bill4) = wild5 := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12,13] ++ ([14,15] ++ ([16,17] ++ ([18,19])))))))))) by decide +kernel]
  iterate 9 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem h5 : Saved s 5 w5 d5 :=
  pinned (advance h4 (by decide) rows4) fineAt4 lowAt4 billAt4
#print axioms h5
