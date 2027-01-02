import Uniform2754ChainWarmProofTraceStream16Q13S4
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream16Q13
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def cached5Grid : Proposal.Grid := eval% Proposal.stageGrid 16 13 1 768205702724696430747035 5 cached4Grid
def cached5 : Bank := Proposal.retrieve cached5Grid
def r5 := patch s.q (s.rank 5 w5) cached5
def w6 := clip s.late r5
def kept5 := [228032842279722586752738342791127629696223,28970056005959747800917235008841204664975,867903443831638234999160353494612654672,4972946363271993706405647770629623905,13639983422445392683562099394130695,22475328796782850788164301144248,24531717892202443579673134476,16898709920810787467872907,0,0,0,0,0,0]
def low5 := [54533041395697611989138716,65849161622306796897920535,42759804474402081234129505,26703274497854948298701094,18504776543383526337333655,8018628605573037221466772,2642449539903104962133407,16782462330268612528976,9033427296231294457,3367232894140311,0,0,0,0]
def wild6 := [2779675984630888067294277571,591362477064716291515228107,65925276262932921272348303,27314619364852572881654366,18557677459785552835255489,8025077806324160843854296,2643045746682576825993616,16820924212330608150240,10672246744767936087,44127357893588645,426032774592764,152807301110,32705467,3167]
def bill5 := pin s 5 w5 r5 d5 kept5 low5
def d6 := cache bill5 s.q wild6

theorem check5L0 : List.all [0,1] (part s 5 w5 cached5) = true := by decide +kernel
theorem check5L1 : List.all [2,3] (part s 5 w5 cached5) = true := by decide +kernel
theorem check5L2 : List.all [4,5] (part s 5 w5 cached5) = true := by decide +kernel
theorem check5L3 : List.all [6,7] (part s 5 w5 cached5) = true := by decide +kernel
theorem check5L4 : List.all [8,9] (part s 5 w5 cached5) = true := by decide +kernel
theorem check5L5 : List.all [10,11] (part s 5 w5 cached5) = true := by decide +kernel
theorem check5L6 : List.all [12,13] (part s 5 w5 cached5) = true := by decide +kernel
theorem rows5 : (List.range (s.q+1)).all (part s 5 w5 cached5) = true := by
  rw [show List.range (s.q+1) = ([0,1] ++ [2,3] ++ [4,5] ++ [6,7] ++ [8,9] ++ [10,11] ++ [12,13]) by decide +kernel]
  simp only [List.all_append,check5L0,check5L1,check5L2,check5L3,check5L4,check5L5,check5L6,Bool.and_self]
theorem fineAt5Block0 : List.map (gross (eligible w5) s.q) [0,1,2,3] = (kept5.drop 0).take 4 := by decide +kernel
theorem fineAt5Block1 : List.map (gross (eligible w5) s.q) [4,5,6,7] = (kept5.drop 4).take 4 := by decide +kernel
theorem fineAt5Block2 : List.map (gross (eligible w5) s.q) [8,9,10,11] = (kept5.drop 8).take 4 := by decide +kernel
theorem fineAt5Block3 : List.map (gross (eligible w5) s.q) [12,13] = (kept5.drop 12).take 2 := by decide +kernel
theorem fineAt5 : (List.range (s.q+1)).map (gross (eligible w5) s.q) = kept5 := by
  rw [show List.range (s.q+1) = ([0,1,2,3] ++ [4,5,6,7] ++ [8,9,10,11] ++ [12,13]) by decide +kernel]
  simp only [List.map_append,fineAt5Block0,fineAt5Block1,fineAt5Block2,fineAt5Block3]
  decide +kernel
theorem lowAt5Block0 : List.map (gross (reject w6 r5) s.q) [0,1,2,3] = (low5.drop 0).take 4 := by decide +kernel
theorem lowAt5Block1 : List.map (gross (reject w6 r5) s.q) [4,5,6,7] = (low5.drop 4).take 4 := by decide +kernel
theorem lowAt5Block2 : List.map (gross (reject w6 r5) s.q) [8,9,10,11] = (low5.drop 8).take 4 := by decide +kernel
theorem lowAt5Block3 : List.map (gross (reject w6 r5) s.q) [12,13] = (low5.drop 12).take 2 := by decide +kernel
theorem lowAt5 : (List.range (s.q+1)).map (gross (reject w6 r5) s.q) = low5 := by
  rw [show List.range (s.q+1) = ([0,1,2,3] ++ [4,5,6,7] ++ [8,9,10,11] ++ [12,13]) by decide +kernel]
  simp only [List.map_append,lowAt5Block0,lowAt5Block1,lowAt5Block2,lowAt5Block3]
  decide +kernel
theorem billAt5Block0 : List.map (bill5) [0,1,2,3] = (wild6.drop 0).take 4 := by decide +kernel
theorem billAt5Block1 : List.map (bill5) [4,5,6,7] = (wild6.drop 4).take 4 := by decide +kernel
theorem billAt5Block2 : List.map (bill5) [8,9,10,11] = (wild6.drop 8).take 4 := by decide +kernel
theorem billAt5Block3 : List.map (bill5) [12,13] = (wild6.drop 12).take 2 := by decide +kernel
theorem billAt5 : (List.range (s.q+1)).map (bill5) = wild6 := by
  rw [show List.range (s.q+1) = ([0,1,2,3] ++ [4,5,6,7] ++ [8,9,10,11] ++ [12,13]) by decide +kernel]
  simp only [List.map_append,billAt5Block0,billAt5Block1,billAt5Block2,billAt5Block3]
  decide +kernel
theorem h6 : Saved s 6 w6 d6 :=
  pinned (advance h5 (by decide) rows5) fineAt5 lowAt5 billAt5
#print axioms h6
