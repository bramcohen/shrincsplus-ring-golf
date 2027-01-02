import Uniform2754ChainWarmProofTraceStream16Q14S2
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream16Q14
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def cached3Grid : Proposal.Grid := eval% Proposal.stageGrid 16 14 1 1076235633916505472714514 3 cached2Grid
def cached3 : Bank := Proposal.retrieve cached3Grid
def r3 := patch s.q (s.rank 3 w3) cached3
def w4 := clip s.late r3
def kept3 := [350206635919575323530744667138780251670391315865,46219954361981510068369692211694264407642919897,1428069507104635373332040455383315953763052863,9276839446707448514687884709276637933975352,29413390654379311760115325557681479242290,56829694963229220729915697124147941621,73826037925280228208993970502115075,67819270230016304908968047845860,45140458014985576415725624756,20682300469106698055525155,0,0,0,0,0]
def low3 := [67328122585963926699196973,71260135798641669135970400,60160071565531054608756123,66577891676752005457544719,39415248401838565969242565,34629799995436611595130124,24798106112885968266447842,9800833658505007782232714,2573892038124553195491960,13161915279915008936390,0,0,0,0,0]
def wild4 := [1987633118887083415583890366718578,522823938184194399564755829555637,30980010458194724978322340602757,1710771676764451196711335526070,230434950796206975075218592492,30038268386948846927959890478,2827728894175701834711471677,190944740185078724781523757,10296023396013479332381697,205462701401427578538461,2021704692374561328527,961390552943770118,307095805779347,59181680213,5205227]
def bill3 := pin s 3 w3 r3 d3 kept3 low3
def d4 := cache bill3 s.q wild4

theorem rows3 : (List.range (s.q+1)).all (part s 3 w3 cached3) = true := by
  rw [show List.range (s.q+1) = ([0] ++ ([1] ++ ([2] ++ ([3] ++ ([4] ++ ([5] ++ ([6] ++ ([7] ++ ([8] ++ ([9] ++ ([10] ++ ([11] ++ ([12] ++ ([13] ++ ([14]))))))))))))))) by decide +kernel]
  iterate 14 refine allChunk (by decide +kernel) ?_
  decide +kernel
theorem fineAt3 : (List.range (s.q+1)).map (gross (eligible w3) s.q) = kept3 := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12,13] ++ ([14])))))))) by decide +kernel]
  iterate 7 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem lowAt3 : (List.range (s.q+1)).map (gross (reject w4 r3) s.q) = low3 := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12,13] ++ ([14])))))))) by decide +kernel]
  iterate 7 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem billAt3 : (List.range (s.q+1)).map (bill3) = wild4 := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12,13] ++ ([14])))))))) by decide +kernel]
  iterate 7 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem h4 : Saved s 4 w4 d4 :=
  pinned (advance h3 (by decide) rows3) fineAt3 lowAt3 billAt3
#print axioms h4
