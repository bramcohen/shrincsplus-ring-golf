import Uniform2754ChainWarmProofTraceStream32Q12S1
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream32Q12
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def cached2Grid : Proposal.Grid := eval% Proposal.stageGrid 32 12 1 1311519765398628909436819 2 cached1Grid
def cached2 : Bank := Proposal.retrieve cached2Grid
def r2 := patch s.q (s.rank 2 w2) cached2
def w3 := clip s.late r2
def kept2 := [59923965464966467268252119812710997795401310172662,6856937186647437451565595136423805533610825957566,193829496977331155668616522553818053335478680697,1002216767712268550178373931976740832773871612,2454176563682108588255446570156116785583015,3569402329744983100114430747366932092904,3389925240914844843336044949994274728,2194663309849856426425714442297793,981092288456652837963604207021,292901346825564149987859224,0,0,0]
def low2 := [10013488739882889342558017,11533926107332447744474363,13347740803809813340450943,17250604381688292833725798,36447338230536770970393025,42712362847049731478335981,19294299126982407584646722,15565332541984161639533810,4054775527717261043461469,331587943836142898972577,0,0,0]
def wild3 := [6063152822871461817522777206540929,2550527019012480627615305741451713,227212472887184590192508514030517,20972873345409836559371462799790,3187871048209016171573163230233,418090176899936837453557602971,39077880233665771386064930447,2538644404714070877792750768,111493489506496993503356952,2998554365513589933908481,27692896711104828624317,6672566280690818924,719106366496251]
def bill2 := pin s 2 w2 r2 d2 kept2 low2
def d3 := cache bill2 s.q wild3

theorem rows2 : (List.range (s.q+1)).all (part s 2 w2 cached2) = true := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12]))))))) by decide +kernel]
  iterate 6 refine allChunk (by decide +kernel) ?_
  decide +kernel
theorem fineAt2 : (List.range (s.q+1)).map (gross (eligible w2) s.q) = kept2 := by
  rw [show List.range (s.q+1) = ([0,1,2,3] ++ ([4,5,6,7] ++ ([8,9,10,11] ++ ([12])))) by decide +kernel]
  iterate 3 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem lowAt2 : (List.range (s.q+1)).map (gross (reject w3 r2) s.q) = low2 := by
  rw [show List.range (s.q+1) = ([0,1,2,3] ++ ([4,5,6,7] ++ ([8,9,10,11] ++ ([12])))) by decide +kernel]
  iterate 3 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem billAt2 : (List.range (s.q+1)).map (bill2) = wild3 := by
  rw [show List.range (s.q+1) = ([0,1,2,3] ++ ([4,5,6,7] ++ ([8,9,10,11] ++ ([12])))) by decide +kernel]
  iterate 3 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem h3 : Saved s 3 w3 d3 :=
  pinned (advance h2 (by decide) rows2) fineAt2 lowAt2 billAt2
#print axioms h3
