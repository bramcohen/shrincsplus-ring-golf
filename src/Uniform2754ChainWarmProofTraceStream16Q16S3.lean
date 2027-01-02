import Uniform2754ChainWarmProofTraceStream16Q16S2
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream16Q16
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def cached3Grid : Proposal.Grid := eval% Proposal.stageGrid 16 16 1 2586557984927882803661983 3 cached2Grid
def cached3 : Bank := Proposal.retrieve cached3Grid
def r3 := patch s.q (s.rank 3 w3) cached3
def w4 := clip s.late r3
def kept3 := [543143642244240215667193061954996118372500502045,75485754309069607575057229979446308184704204245,2425891003155824259332198546783268797580993809,17916686180708360599373161933466938759067828,66116825851079797830881509241773564005953,151569271716932886342288366535404268810,238455024776078659962522568927207349,271676902592846244744585813892503,230799131627654559205316148824,138805821486448185134252487,0,0,0,0,0,0,0]
def low3 := [212306084080205893093292561,210150429094681715192037807,219497085872062409200845813,149878100261313729383418687,123630082774537599077384506,94126082345241140115947943,82885129841168368328542263,30137946478037931577194977,10198909776894027385762232,95405801410265295257912,0,0,0,0,0,0,0]
def wild4 := [17078190565748987674352200271097976,4623892164263256638722396634691798,282881707381094876502657005202291,16057862664056342820997663310958,2148069359658981575452356941166,279463922167881429427115087934,26196902264053652997277025103,1719455602453107633917240519,82341051797186989416384373,1899018964666734672781158,19199835188463174505829,13506230245887242552,7098082847744734,2702951918631,705168438,112843,10]
def bill3 := pin s 3 w3 r3 d3 kept3 low3
def d4 := cache bill3 s.q wild4

theorem rows3 : (List.range (s.q+1)).all (part s 3 w3 cached3) = true := by
  rw [show List.range (s.q+1) = ([0] ++ ([1] ++ ([2] ++ ([3] ++ ([4] ++ ([5] ++ ([6] ++ ([7] ++ ([8] ++ ([9] ++ ([10] ++ ([11] ++ ([12] ++ ([13] ++ ([14] ++ ([15] ++ ([16]))))))))))))))))) by decide +kernel]
  iterate 16 refine allChunk (by decide +kernel) ?_
  decide +kernel
theorem fineAt3 : (List.range (s.q+1)).map (gross (eligible w3) s.q) = kept3 := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12,13] ++ ([14,15] ++ ([16]))))))))) by decide +kernel]
  iterate 8 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem lowAt3 : (List.range (s.q+1)).map (gross (reject w4 r3) s.q) = low3 := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12,13] ++ ([14,15] ++ ([16]))))))))) by decide +kernel]
  iterate 8 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem billAt3 : (List.range (s.q+1)).map (bill3) = wild4 := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12,13] ++ ([14,15] ++ ([16]))))))))) by decide +kernel]
  iterate 8 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem h4 : Saved s 4 w4 d4 :=
  pinned (advance h3 (by decide) rows3) fineAt3 lowAt3 billAt3
#print axioms h4
