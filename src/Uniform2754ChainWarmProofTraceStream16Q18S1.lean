import Uniform2754ChainWarmProofTraceStream16Q18S0
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream16Q18
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def cached1Grid : Proposal.Grid := eval% Proposal.stageGrid 16 18 1 7925875661574088883918455 1 cached0Grid
def cached1 : Bank := Proposal.retrieve cached1Grid
def r1 := patch s.q (s.rank 1 w1) cached1
def w2 := clip s.late r1
def kept1 := [559985014452002858796821504470805445939840874679730125,100885930447128119538379157318506748794994887147484396,3012630183156980280922654712243523383957613868198348,20207409285666185800875155923056801246322622878197,67836573477845131093651015948821204247075621830,142751226564103462504868177120333624747973270,208990113393309427808141071558225262180594,225495974604035424078976850840535411882,185351029256661318103803069998907700,112935658927138797401204084324664,0,0,0,0,0,0,0,0,0]
def low1 := [147921417541267041691574440,154523865235259185358521525,181325561645144110843671231,200210616399237418944859394,206078158439016682480992850,267521487411369327808604601,199231285967835420439811496,152588911856185733470551913,82323715373646751342656034,26011889748031748248460459,0,0,0,0,0,0,0,0,0]
def wild2 := [402580487755462473632058843345231130538,377659258375170601346286159208366959808,167732083986164897762675211584357669207,49556573906296828028207159411805802811,9781527820002587706247640539569494057,1322481120652104436294839753221872014,124333250662297457480407325143342445,8069419722222105435802526371875822,346068337186558879495257111487518,8711107500728992414699913883030,94008101249113798554346878787,86344491816834190246702138,62262848791737065570229,34881622552831674212,14885433969670971,4678229271595,1021331999,138405,10]
def bill1 := pin s 1 w1 r1 d1 kept1 low1
def d2 := cache bill1 s.q wild2

theorem rows1 : (List.range (s.q+1)).all (part s 1 w1 cached1) = true := by
  rw [show List.range (s.q+1) = ([0] ++ ([1] ++ ([2] ++ ([3] ++ ([4] ++ ([5] ++ ([6] ++ ([7] ++ ([8] ++ ([9] ++ ([10] ++ ([11] ++ ([12] ++ ([13] ++ ([14] ++ ([15] ++ ([16] ++ ([17] ++ ([18]))))))))))))))))))) by decide +kernel]
  iterate 18 refine allChunk (by decide +kernel) ?_
  decide +kernel
theorem fineAt1 : (List.range (s.q+1)).map (gross (eligible w1) s.q) = kept1 := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12,13] ++ ([14,15] ++ ([16,17] ++ ([18])))))))))) by decide +kernel]
  iterate 9 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem lowAt1 : (List.range (s.q+1)).map (gross (reject w2 r1) s.q) = low1 := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12,13] ++ ([14,15] ++ ([16,17] ++ ([18])))))))))) by decide +kernel]
  iterate 9 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem billAt1 : (List.range (s.q+1)).map (bill1) = wild2 := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12,13] ++ ([14,15] ++ ([16,17] ++ ([18])))))))))) by decide +kernel]
  iterate 9 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem h2 : Saved s 2 w2 d2 :=
  pinned (advance h1 (by decide) rows1) fineAt1 lowAt1 billAt1
#print axioms h2
