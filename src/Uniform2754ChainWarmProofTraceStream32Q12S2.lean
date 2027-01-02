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

theorem check2L0 : List.all [0,1] (part s 2 w2 cached2) = true := by decide +kernel
theorem check2L1 : List.all [2,3] (part s 2 w2 cached2) = true := by decide +kernel
theorem check2L2 : List.all [4,5] (part s 2 w2 cached2) = true := by decide +kernel
theorem check2L3 : List.all [6,7] (part s 2 w2 cached2) = true := by decide +kernel
theorem check2L4 : List.all [8,9] (part s 2 w2 cached2) = true := by decide +kernel
theorem check2L5 : List.all [10,11] (part s 2 w2 cached2) = true := by decide +kernel
theorem check2L6 : List.all [12] (part s 2 w2 cached2) = true := by decide +kernel
theorem rows2 : (List.range (s.q+1)).all (part s 2 w2 cached2) = true := by
  rw [show List.range (s.q+1) = ([0,1] ++ [2,3] ++ [4,5] ++ [6,7] ++ [8,9] ++ [10,11] ++ [12]) by decide +kernel]
  simp only [List.all_append,check2L0,check2L1,check2L2,check2L3,check2L4,check2L5,check2L6,Bool.and_self]
theorem fineAt2Block0 : List.map (gross (eligible w2) s.q) [0,1,2,3] = (kept2.drop 0).take 4 := by decide +kernel
theorem fineAt2Block1 : List.map (gross (eligible w2) s.q) [4,5,6,7] = (kept2.drop 4).take 4 := by decide +kernel
theorem fineAt2Block2 : List.map (gross (eligible w2) s.q) [8,9,10,11] = (kept2.drop 8).take 4 := by decide +kernel
theorem fineAt2Block3 : List.map (gross (eligible w2) s.q) [12] = (kept2.drop 12).take 1 := by decide +kernel
theorem fineAt2 : (List.range (s.q+1)).map (gross (eligible w2) s.q) = kept2 := by
  rw [show List.range (s.q+1) = ([0,1,2,3] ++ [4,5,6,7] ++ [8,9,10,11] ++ [12]) by decide +kernel]
  simp only [List.map_append,fineAt2Block0,fineAt2Block1,fineAt2Block2,fineAt2Block3]
  decide +kernel
theorem lowAt2Block0 : List.map (gross (reject w3 r2) s.q) [0,1,2,3] = (low2.drop 0).take 4 := by decide +kernel
theorem lowAt2Block1 : List.map (gross (reject w3 r2) s.q) [4,5,6,7] = (low2.drop 4).take 4 := by decide +kernel
theorem lowAt2Block2 : List.map (gross (reject w3 r2) s.q) [8,9,10,11] = (low2.drop 8).take 4 := by decide +kernel
theorem lowAt2Block3 : List.map (gross (reject w3 r2) s.q) [12] = (low2.drop 12).take 1 := by decide +kernel
theorem lowAt2 : (List.range (s.q+1)).map (gross (reject w3 r2) s.q) = low2 := by
  rw [show List.range (s.q+1) = ([0,1,2,3] ++ [4,5,6,7] ++ [8,9,10,11] ++ [12]) by decide +kernel]
  simp only [List.map_append,lowAt2Block0,lowAt2Block1,lowAt2Block2,lowAt2Block3]
  decide +kernel
theorem billAt2Block0 : List.map (bill2) [0,1,2,3] = (wild3.drop 0).take 4 := by decide +kernel
theorem billAt2Block1 : List.map (bill2) [4,5,6,7] = (wild3.drop 4).take 4 := by decide +kernel
theorem billAt2Block2 : List.map (bill2) [8,9,10,11] = (wild3.drop 8).take 4 := by decide +kernel
theorem billAt2Block3 : List.map (bill2) [12] = (wild3.drop 12).take 1 := by decide +kernel
theorem billAt2 : (List.range (s.q+1)).map (bill2) = wild3 := by
  rw [show List.range (s.q+1) = ([0,1,2,3] ++ [4,5,6,7] ++ [8,9,10,11] ++ [12]) by decide +kernel]
  simp only [List.map_append,billAt2Block0,billAt2Block1,billAt2Block2,billAt2Block3]
  decide +kernel
theorem h3 : Saved s 3 w3 d3 :=
  pinned (advance h2 (by decide) rows2) fineAt2 lowAt2 billAt2
#print axioms h3
