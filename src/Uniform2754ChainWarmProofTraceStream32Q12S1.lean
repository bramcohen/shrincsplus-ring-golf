import Uniform2754ChainWarmProofTraceStream32Q12S0
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream32Q12
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def cached1Grid : Proposal.Grid := eval% Proposal.stageGrid 32 12 1 1311519765398628909436819 1 cached0Grid
def cached1 : Bank := Proposal.retrieve cached1Grid
def r1 := patch s.q (s.rank 1 w1) cached1
def w2 := clip s.late r1
def kept1 := [62998982869972538949893343445410472013563141099123099,8802967526455251054285176961852946150564569654035874,212720011534542645293069702991718326411427142163892,974583123534371316810670390183666848882781038141,2125062431394484012744858037424318430304571495,2757813544987868609204339382159140629601500,2339967167550624982374276344448535990061,1354740538437402978367763446865384727,542087439377363767269226163031945,145876625352114916853962307699,0,0,0]
def low1 := [0,0,0,0,1079778290584759071029288,655204321782054860773637,1648039898013643584724731,2866360836937606502174840,5606877119006340152891197,822767346361953691933268,0,0,0]
def wild2 := [274914019274657421452428002273452565,196793637699743579991700669749245803,63459390211200544020320241021524165,17265417659283663772109668423926817,3361794335601915483336209408784358,452706795169368968812209934914320,42441928641123377135772113339072,2745603490670473061418207259351,117109082595455328927474610478,2913532675468903375182488843,30273397063961957073048426,7239440900183168248735,774511502329947039]
def bill1 := pin s 1 w1 r1 d1 kept1 low1
def d2 := cache bill1 s.q wild2

theorem rows1 : (List.range (s.q+1)).all (part s 1 w1 cached1) = true := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12]))))))) by decide +kernel]
  iterate 6 refine allChunk (by decide +kernel) ?_
  decide +kernel
theorem fineAt1 : (List.range (s.q+1)).map (gross (eligible w1) s.q) = kept1 := by
  rw [show List.range (s.q+1) = ([0,1,2,3] ++ ([4,5,6,7] ++ ([8,9,10,11] ++ ([12])))) by decide +kernel]
  iterate 3 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem lowAt1 : (List.range (s.q+1)).map (gross (reject w2 r1) s.q) = low1 := by
  rw [show List.range (s.q+1) = ([0,1,2,3] ++ ([4,5,6,7] ++ ([8,9,10,11] ++ ([12])))) by decide +kernel]
  iterate 3 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem billAt1 : (List.range (s.q+1)).map (bill1) = wild2 := by
  rw [show List.range (s.q+1) = ([0,1,2,3] ++ ([4,5,6,7] ++ ([8,9,10,11] ++ ([12])))) by decide +kernel]
  iterate 3 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem h2 : Saved s 2 w2 d2 :=
  pinned (advance h1 (by decide) rows1) fineAt1 lowAt1 billAt1
#print axioms h2
