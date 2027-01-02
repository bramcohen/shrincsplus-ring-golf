import Uniform2754ChainWarmProofTraceStream16Q12S2
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream16Q12
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def cached3Grid : Proposal.Grid := eval% Proposal.stageGrid 16 12 1 590516952251468455727555 3 cached2Grid
def cached3 : Bank := Proposal.retrieve cached3Grid
def r3 := patch s.q (s.rank 3 w3) cached3
def w4 := clip s.late r3
def kept3 := [213422412068254090176373766198391440507515850830,26600799491132984520979270220886808076074678474,787356266469154249647596666943487196474799124,4386827939413587333977961478502405276998376,11576674276462937555440686970640367504109,18122888156984239157715930086457677021,18501650590731786488502057560696334,12860286055207912153963298784543,6163181604621564410204523076,1653544435151705274720172,0,0,0]
def low3 := [16669190657774216760894846,18295215050705759780062758,23006915388949132678059407,23228787400788031048270992,27191564382765867007632083,16363522978982408733116967,11002624568640581619929192,5221112437516122191906054,935750496757515361234455,1120345181856984698596,0,0,0]
def wild4 := [125533321465651790569107679808792,31988949053689062881446377197849,1832076699568120300111615495496,98051832702204581068715126581,13313239556670664140256329276,1748151211571524652325361397,172660542511859717047451251,15656569818034403175436625,1379737205881028473640378,12130015242641491904729,114255705072787794697,27642059085398250,2991043290088]
def bill3 := pin s 3 w3 r3 d3 kept3 low3
def d4 := cache bill3 s.q wild4

theorem check3L0 : List.all [0,1] (part s 3 w3 cached3) = true := by decide +kernel
theorem check3L1 : List.all [2,3] (part s 3 w3 cached3) = true := by decide +kernel
theorem check3L2 : List.all [4,5] (part s 3 w3 cached3) = true := by decide +kernel
theorem check3L3 : List.all [6,7] (part s 3 w3 cached3) = true := by decide +kernel
theorem check3L4 : List.all [8,9] (part s 3 w3 cached3) = true := by decide +kernel
theorem check3L5 : List.all [10,11] (part s 3 w3 cached3) = true := by decide +kernel
theorem check3L6 : List.all [12] (part s 3 w3 cached3) = true := by decide +kernel
theorem rows3 : (List.range (s.q+1)).all (part s 3 w3 cached3) = true := by
  rw [show List.range (s.q+1) = ([0,1] ++ [2,3] ++ [4,5] ++ [6,7] ++ [8,9] ++ [10,11] ++ [12]) by decide +kernel]
  simp only [List.all_append,check3L0,check3L1,check3L2,check3L3,check3L4,check3L5,check3L6,Bool.and_self]
theorem fineAt3Block0 : List.map (gross (eligible w3) s.q) [0,1,2,3] = (kept3.drop 0).take 4 := by decide +kernel
theorem fineAt3Block1 : List.map (gross (eligible w3) s.q) [4,5,6,7] = (kept3.drop 4).take 4 := by decide +kernel
theorem fineAt3Block2 : List.map (gross (eligible w3) s.q) [8,9,10,11] = (kept3.drop 8).take 4 := by decide +kernel
theorem fineAt3Block3 : List.map (gross (eligible w3) s.q) [12] = (kept3.drop 12).take 1 := by decide +kernel
theorem fineAt3 : (List.range (s.q+1)).map (gross (eligible w3) s.q) = kept3 := by
  rw [show List.range (s.q+1) = ([0,1,2,3] ++ [4,5,6,7] ++ [8,9,10,11] ++ [12]) by decide +kernel]
  simp only [List.map_append,fineAt3Block0,fineAt3Block1,fineAt3Block2,fineAt3Block3]
  decide +kernel
theorem lowAt3Block0 : List.map (gross (reject w4 r3) s.q) [0,1,2,3] = (low3.drop 0).take 4 := by decide +kernel
theorem lowAt3Block1 : List.map (gross (reject w4 r3) s.q) [4,5,6,7] = (low3.drop 4).take 4 := by decide +kernel
theorem lowAt3Block2 : List.map (gross (reject w4 r3) s.q) [8,9,10,11] = (low3.drop 8).take 4 := by decide +kernel
theorem lowAt3Block3 : List.map (gross (reject w4 r3) s.q) [12] = (low3.drop 12).take 1 := by decide +kernel
theorem lowAt3 : (List.range (s.q+1)).map (gross (reject w4 r3) s.q) = low3 := by
  rw [show List.range (s.q+1) = ([0,1,2,3] ++ [4,5,6,7] ++ [8,9,10,11] ++ [12]) by decide +kernel]
  simp only [List.map_append,lowAt3Block0,lowAt3Block1,lowAt3Block2,lowAt3Block3]
  decide +kernel
theorem billAt3Block0 : List.map (bill3) [0,1,2,3] = (wild4.drop 0).take 4 := by decide +kernel
theorem billAt3Block1 : List.map (bill3) [4,5,6,7] = (wild4.drop 4).take 4 := by decide +kernel
theorem billAt3Block2 : List.map (bill3) [8,9,10,11] = (wild4.drop 8).take 4 := by decide +kernel
theorem billAt3Block3 : List.map (bill3) [12] = (wild4.drop 12).take 1 := by decide +kernel
theorem billAt3 : (List.range (s.q+1)).map (bill3) = wild4 := by
  rw [show List.range (s.q+1) = ([0,1,2,3] ++ [4,5,6,7] ++ [8,9,10,11] ++ [12]) by decide +kernel]
  simp only [List.map_append,billAt3Block0,billAt3Block1,billAt3Block2,billAt3Block3]
  decide +kernel
theorem h4 : Saved s 4 w4 d4 :=
  pinned (advance h3 (by decide) rows3) fineAt3 lowAt3 billAt3
#print axioms h4
