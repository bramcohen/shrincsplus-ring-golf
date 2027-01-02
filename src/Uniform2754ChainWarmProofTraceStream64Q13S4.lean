import Uniform2754ChainWarmProofTraceStream64Q13S3
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream64Q13
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def cached4Grid : Proposal.Grid := eval% Proposal.stageGrid 64 13 1 49891345432863634314724606 4 cached3Grid
def cached4 : Bank := Proposal.retrieve cached4Grid
def r4 := patch s.q (s.rank 4 w4) cached4
def w5 := clip s.late r4
def kept4 := [14182146948366143198760672433574896188332069,1793370308163198590083271653757624731062107,53577092924879115968934905483032025383377,304898973426183748208268506157036706495,830431715453512848172759614822855808,1358913000677645385949022799881988,1473229765037500878649300007311,1010396968370795064451129494,0,0,0,0,0,0]
def low4 := [3523556949485141706694096040,4264905315156717237111857241,2829808356720161484739452945,1717040681606941065636496469,1224405606964890520580434750,540307158209357706668320256,161726593269382840554449266,1026901928505479910475164,551814196259915499791,205357883348631094,0,0,0,0]
def wild5 := [98900477480344952298219359151,24014599268627267714465753611,3784102713265584788349907681,1749730713758492741721899855,1227646820901527422832663912,540704651595360160534355192,161763332401774128670635504,1029272043999477114127173,652810386245596817451,2717538763063505359,26259271017328618,9415397509064,2014512954,194928]
def bill4 := pin s 4 w4 r4 d4 kept4 low4
def d5 := cache bill4 s.q wild5

theorem rows4 : (List.range (s.q+1)).all (part s 4 w4 cached4) = true := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12,13]))))))) by decide +kernel]
  iterate 6 refine allChunk (by decide +kernel) ?_
  decide +kernel
theorem fineAt4 : (List.range (s.q+1)).map (gross (eligible w4) s.q) = kept4 := by
  rw [show List.range (s.q+1) = ([0,1,2,3] ++ ([4,5,6,7] ++ ([8,9,10,11] ++ ([12,13])))) by decide +kernel]
  iterate 3 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem lowAt4 : (List.range (s.q+1)).map (gross (reject w5 r4) s.q) = low4 := by
  rw [show List.range (s.q+1) = ([0,1,2,3] ++ ([4,5,6,7] ++ ([8,9,10,11] ++ ([12,13])))) by decide +kernel]
  iterate 3 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem billAt4 : (List.range (s.q+1)).map (bill4) = wild5 := by
  rw [show List.range (s.q+1) = ([0,1,2,3] ++ ([4,5,6,7] ++ ([8,9,10,11] ++ ([12,13])))) by decide +kernel]
  iterate 3 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem h5 : Saved s 5 w5 d5 :=
  pinned (advance h4 (by decide) rows4) fineAt4 lowAt4 billAt4
#print axioms h5
