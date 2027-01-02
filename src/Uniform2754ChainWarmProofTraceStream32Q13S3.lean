import Uniform2754ChainWarmProofTraceStream32Q13S2
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream32Q13
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def cached3Grid : Proposal.Grid := eval% Proposal.stageGrid 32 13 1 1550109641706555465193274 3 cached2Grid
def cached3 : Bank := Proposal.retrieve cached3Grid
def r3 := patch s.q (s.rank 3 w3) cached3
def w4 := clip s.late r3
def kept3 := [61582834428925668789453070449478367996057694702,7783809960957049403602326080937925195696873200,233011353067120265163400008184678388738260265,1359705800537426329183419583332277070806882,3808383835920925370627746731582079103820,6415272473101538796645314935972594633,7164870588928766431212631972933467,5564829435420790984208209812770,3060205534607357416783983375,0,0,0,0,0]
def low3 := [118426798631061249291054484,116051805405014687667400357,85771603960800693042571361,67041533823341749219443463,72206905978239747298314250,45496549555605454392014493,27240890636673311823621747,11299959870706243743514193,696133915350685940013042,873659529624190413761,0,0,0,0]
def wild4 := [128900554446981152731863142341509,32861837862342123772858901087563,1884082784820330265522820503043,99066719855618624764280814587,13290889816104284311649300012,1767017700115379768501383665,188058140432870638026117892,21691171451984869456971903,1138890911731070978391982,11882571085339545684658,115039779217685020545,41294492121239479,8845446358421,856887256]
def bill3 := pin s 3 w3 r3 d3 kept3 low3
def d4 := cache bill3 s.q wild4

theorem check3L0 : List.all [0,1] (part s 3 w3 cached3) = true := by decide +kernel
theorem check3L1 : List.all [2,3] (part s 3 w3 cached3) = true := by decide +kernel
theorem check3L2 : List.all [4,5] (part s 3 w3 cached3) = true := by decide +kernel
theorem check3L3 : List.all [6,7] (part s 3 w3 cached3) = true := by decide +kernel
theorem check3L4 : List.all [8,9] (part s 3 w3 cached3) = true := by decide +kernel
theorem check3L5 : List.all [10,11] (part s 3 w3 cached3) = true := by decide +kernel
theorem check3L6 : List.all [12,13] (part s 3 w3 cached3) = true := by decide +kernel
theorem rows3 : (List.range (s.q+1)).all (part s 3 w3 cached3) = true := by
  rw [show List.range (s.q+1) = ([0,1] ++ [2,3] ++ [4,5] ++ [6,7] ++ [8,9] ++ [10,11] ++ [12,13]) by decide +kernel]
  simp only [List.all_append,check3L0,check3L1,check3L2,check3L3,check3L4,check3L5,check3L6,Bool.and_self]
theorem fineAt3Block0 : List.map (gross (eligible w3) s.q) [0,1,2,3] = (kept3.drop 0).take 4 := by decide +kernel
theorem fineAt3Block1 : List.map (gross (eligible w3) s.q) [4,5,6,7] = (kept3.drop 4).take 4 := by decide +kernel
theorem fineAt3Block2 : List.map (gross (eligible w3) s.q) [8,9,10,11] = (kept3.drop 8).take 4 := by decide +kernel
theorem fineAt3Block3 : List.map (gross (eligible w3) s.q) [12,13] = (kept3.drop 12).take 2 := by decide +kernel
theorem fineAt3 : (List.range (s.q+1)).map (gross (eligible w3) s.q) = kept3 := by
  rw [show List.range (s.q+1) = ([0,1,2,3] ++ [4,5,6,7] ++ [8,9,10,11] ++ [12,13]) by decide +kernel]
  simp only [List.map_append,fineAt3Block0,fineAt3Block1,fineAt3Block2,fineAt3Block3]
  decide +kernel
theorem lowAt3Block0 : List.map (gross (reject w4 r3) s.q) [0,1,2,3] = (low3.drop 0).take 4 := by decide +kernel
theorem lowAt3Block1 : List.map (gross (reject w4 r3) s.q) [4,5,6,7] = (low3.drop 4).take 4 := by decide +kernel
theorem lowAt3Block2 : List.map (gross (reject w4 r3) s.q) [8,9,10,11] = (low3.drop 8).take 4 := by decide +kernel
theorem lowAt3Block3 : List.map (gross (reject w4 r3) s.q) [12,13] = (low3.drop 12).take 2 := by decide +kernel
theorem lowAt3 : (List.range (s.q+1)).map (gross (reject w4 r3) s.q) = low3 := by
  rw [show List.range (s.q+1) = ([0,1,2,3] ++ [4,5,6,7] ++ [8,9,10,11] ++ [12,13]) by decide +kernel]
  simp only [List.map_append,lowAt3Block0,lowAt3Block1,lowAt3Block2,lowAt3Block3]
  decide +kernel
theorem billAt3Block0 : List.map (bill3) [0,1,2,3] = (wild4.drop 0).take 4 := by decide +kernel
theorem billAt3Block1 : List.map (bill3) [4,5,6,7] = (wild4.drop 4).take 4 := by decide +kernel
theorem billAt3Block2 : List.map (bill3) [8,9,10,11] = (wild4.drop 8).take 4 := by decide +kernel
theorem billAt3Block3 : List.map (bill3) [12,13] = (wild4.drop 12).take 2 := by decide +kernel
theorem billAt3 : (List.range (s.q+1)).map (bill3) = wild4 := by
  rw [show List.range (s.q+1) = ([0,1,2,3] ++ [4,5,6,7] ++ [8,9,10,11] ++ [12,13]) by decide +kernel]
  simp only [List.map_append,billAt3Block0,billAt3Block1,billAt3Block2,billAt3Block3]
  decide +kernel
theorem h4 : Saved s 4 w4 d4 :=
  pinned (advance h3 (by decide) rows3) fineAt3 lowAt3 billAt3
#print axioms h4
