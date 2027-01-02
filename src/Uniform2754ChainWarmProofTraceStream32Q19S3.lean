import Uniform2754ChainWarmProofTraceStream32Q19S2
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream32Q19
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def cached3Grid : Proposal.Grid := eval% Proposal.stageGrid 32 19 1 17101809867907415414443072 3 cached2Grid
def cached3 : Bank := Proposal.retrieve cached3Grid
def r3 := patch s.q (s.rank 3 w3) cached3
def w4 := clip s.late r3
def kept3 := [211947254344347103918157830398853322863209332355,31084137702053364072628108897189250236240525901,1041990365235804507044728778929171234396417898,8747211243497180313071116401531928640218134,37596150564264113581044365687362683187203,102377508553145596583852936035171287459,195233559873404371791739091498061074,275782886589416779162033245601534,297836357920785275772747192688,218945357196989144827619180,0,0,0,0,0,0,0,0,0,0]
def low3 := [1651699515451490220431797689,1495384069168895913044912204,1351251525548919539178422723,1499957375118441217474257097,859834259039437714323700228,817906057278748764318142677,675848282187347099321375435,272606191931476628274729148,49843810722698935796206288,221799550156241614797236,0,0,0,0,0,0,0,0,0,0]
def wild4 := [51906486192691542963073361555479778,14411310804325924966892311132972793,906623744357934980243602008285517,51370031763636081257420134969678,6688746122434723861763262354583,867639430018843577789276411116,81770122552349562444817734982,5526775871854915292406634248,274839220523484879387891552,5880513949096117405710396,61347114227849763108374,63573284698244552745,52558092128308686,34469878714514,17716088479,6986623,2043,2,2,2]
def bill3 := pin s 3 w3 r3 d3 kept3 low3
def d4 := cache bill3 s.q wild4

theorem rows3 : (List.range (s.q+1)).all (part s 3 w3 cached3) = true := by
  rw [show List.range (s.q+1) = ([0] ++ ([1] ++ ([2] ++ ([3] ++ ([4] ++ ([5] ++ ([6] ++ ([7] ++ ([8] ++ ([9] ++ ([10] ++ ([11] ++ ([12] ++ ([13] ++ ([14] ++ ([15] ++ ([16] ++ ([17] ++ ([18] ++ ([19])))))))))))))))))))) by decide +kernel]
  iterate 19 refine allChunk (by decide +kernel) ?_
  decide +kernel
theorem fineAt3 : (List.range (s.q+1)).map (gross (eligible w3) s.q) = kept3 := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12,13] ++ ([14,15] ++ ([16,17] ++ ([18,19])))))))))) by decide +kernel]
  iterate 9 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem lowAt3 : (List.range (s.q+1)).map (gross (reject w4 r3) s.q) = low3 := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12,13] ++ ([14,15] ++ ([16,17] ++ ([18,19])))))))))) by decide +kernel]
  iterate 9 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem billAt3 : (List.range (s.q+1)).map (bill3) = wild4 := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12,13] ++ ([14,15] ++ ([16,17] ++ ([18,19])))))))))) by decide +kernel]
  iterate 9 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem h4 : Saved s 4 w4 d4 :=
  pinned (advance h3 (by decide) rows3) fineAt3 lowAt3 billAt3
#print axioms h4
