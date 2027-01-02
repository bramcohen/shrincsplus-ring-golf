import Uniform2754ChainWarmProofTraceStream32Q16S3
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream32Q16
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def cached4Grid : Proposal.Grid := eval% Proposal.stageGrid 32 16 1 3914122112914903339345742 4 cached3Grid
def cached4 : Bank := Proposal.retrieve cached4Grid
def r4 := patch s.q (s.rank 4 w4) cached4
def w5 := clip s.late r4
def kept4 := [121121757460426555164616846890813334500686577,16572380115569855633411174689562990480458188,525308313072288770457621728783949277866639,3671509715126251342638079057392564993796,12745242183657886967360376622165275865,27423861219933556456171987515062739,40450626479768535344338449865977,43128702211051340910574821537,30241459793301885722005215,0,0,0,0,0,0,0,0]
def low4 := [323837692665253209308497533,302416931328402586539946958,232197312982977317496533633,275139104385874693572201450,139688437504706548136049436,109500587902585703368127805,49499762487397356114620626,6616211386892010695077560,35466522250805149652780,20565449563628996959,0,0,0,0,0,0,0]
def wild5 := [11008244170927822349002434554759,2432061227822041720235690345570,120891720927724028674752077222,4534726424077552510007314625,603722267338514105060150218,169072173538555690001928024,55067800795948323750731860,6976585274271072834670910,50866202381643802741600,405863699115038558816,4103363294467843508,2879346894564429,1509420324743,573336011,149197,25,2]
def bill4 := pin s 4 w4 r4 d4 kept4 low4
def d5 := cache bill4 s.q wild5

theorem check4L0 : List.all [0] (part s 4 w4 cached4) = true := by decide +kernel
theorem check4L1 : List.all [1] (part s 4 w4 cached4) = true := by decide +kernel
theorem check4L2 : List.all [2] (part s 4 w4 cached4) = true := by decide +kernel
theorem check4L3 : List.all [3] (part s 4 w4 cached4) = true := by decide +kernel
theorem check4L4 : List.all [4] (part s 4 w4 cached4) = true := by decide +kernel
theorem check4L5 : List.all [5] (part s 4 w4 cached4) = true := by decide +kernel
theorem check4L6 : List.all [6] (part s 4 w4 cached4) = true := by decide +kernel
theorem check4L7 : List.all [7] (part s 4 w4 cached4) = true := by decide +kernel
theorem check4L8 : List.all [8] (part s 4 w4 cached4) = true := by decide +kernel
theorem check4L9 : List.all [9] (part s 4 w4 cached4) = true := by decide +kernel
theorem check4L10 : List.all [10] (part s 4 w4 cached4) = true := by decide +kernel
theorem check4L11 : List.all [11] (part s 4 w4 cached4) = true := by decide +kernel
theorem check4L12 : List.all [12] (part s 4 w4 cached4) = true := by decide +kernel
theorem check4L13 : List.all [13] (part s 4 w4 cached4) = true := by decide +kernel
theorem check4L14 : List.all [14] (part s 4 w4 cached4) = true := by decide +kernel
theorem check4L15 : List.all [15] (part s 4 w4 cached4) = true := by decide +kernel
theorem check4L16 : List.all [16] (part s 4 w4 cached4) = true := by decide +kernel
theorem rows4 : (List.range (s.q+1)).all (part s 4 w4 cached4) = true := by
  rw [show List.range (s.q+1) = ([0] ++ [1] ++ [2] ++ [3] ++ [4] ++ [5] ++ [6] ++ [7] ++ [8] ++ [9] ++ [10] ++ [11] ++ [12] ++ [13] ++ [14] ++ [15] ++ [16]) by decide +kernel]
  simp only [List.all_append,check4L0,check4L1,check4L2,check4L3,check4L4,check4L5,check4L6,check4L7,check4L8,check4L9,check4L10,check4L11,check4L12,check4L13,check4L14,check4L15,check4L16,Bool.and_self]
theorem fineAt4Block0 : List.map (gross (eligible w4) s.q) [0,1] = (kept4.drop 0).take 2 := by decide +kernel
theorem fineAt4Block1 : List.map (gross (eligible w4) s.q) [2,3] = (kept4.drop 2).take 2 := by decide +kernel
theorem fineAt4Block2 : List.map (gross (eligible w4) s.q) [4,5] = (kept4.drop 4).take 2 := by decide +kernel
theorem fineAt4Block3 : List.map (gross (eligible w4) s.q) [6,7] = (kept4.drop 6).take 2 := by decide +kernel
theorem fineAt4Block4 : List.map (gross (eligible w4) s.q) [8,9] = (kept4.drop 8).take 2 := by decide +kernel
theorem fineAt4Block5 : List.map (gross (eligible w4) s.q) [10,11] = (kept4.drop 10).take 2 := by decide +kernel
theorem fineAt4Block6 : List.map (gross (eligible w4) s.q) [12,13] = (kept4.drop 12).take 2 := by decide +kernel
theorem fineAt4Block7 : List.map (gross (eligible w4) s.q) [14,15] = (kept4.drop 14).take 2 := by decide +kernel
theorem fineAt4Block8 : List.map (gross (eligible w4) s.q) [16] = (kept4.drop 16).take 1 := by decide +kernel
theorem fineAt4 : (List.range (s.q+1)).map (gross (eligible w4) s.q) = kept4 := by
  rw [show List.range (s.q+1) = ([0,1] ++ [2,3] ++ [4,5] ++ [6,7] ++ [8,9] ++ [10,11] ++ [12,13] ++ [14,15] ++ [16]) by decide +kernel]
  simp only [List.map_append,fineAt4Block0,fineAt4Block1,fineAt4Block2,fineAt4Block3,fineAt4Block4,fineAt4Block5,fineAt4Block6,fineAt4Block7,fineAt4Block8]
  decide +kernel
theorem lowAt4Block0 : List.map (gross (reject w5 r4) s.q) [0,1] = (low4.drop 0).take 2 := by decide +kernel
theorem lowAt4Block1 : List.map (gross (reject w5 r4) s.q) [2,3] = (low4.drop 2).take 2 := by decide +kernel
theorem lowAt4Block2 : List.map (gross (reject w5 r4) s.q) [4,5] = (low4.drop 4).take 2 := by decide +kernel
theorem lowAt4Block3 : List.map (gross (reject w5 r4) s.q) [6,7] = (low4.drop 6).take 2 := by decide +kernel
theorem lowAt4Block4 : List.map (gross (reject w5 r4) s.q) [8,9] = (low4.drop 8).take 2 := by decide +kernel
theorem lowAt4Block5 : List.map (gross (reject w5 r4) s.q) [10,11] = (low4.drop 10).take 2 := by decide +kernel
theorem lowAt4Block6 : List.map (gross (reject w5 r4) s.q) [12,13] = (low4.drop 12).take 2 := by decide +kernel
theorem lowAt4Block7 : List.map (gross (reject w5 r4) s.q) [14,15] = (low4.drop 14).take 2 := by decide +kernel
theorem lowAt4Block8 : List.map (gross (reject w5 r4) s.q) [16] = (low4.drop 16).take 1 := by decide +kernel
theorem lowAt4 : (List.range (s.q+1)).map (gross (reject w5 r4) s.q) = low4 := by
  rw [show List.range (s.q+1) = ([0,1] ++ [2,3] ++ [4,5] ++ [6,7] ++ [8,9] ++ [10,11] ++ [12,13] ++ [14,15] ++ [16]) by decide +kernel]
  simp only [List.map_append,lowAt4Block0,lowAt4Block1,lowAt4Block2,lowAt4Block3,lowAt4Block4,lowAt4Block5,lowAt4Block6,lowAt4Block7,lowAt4Block8]
  decide +kernel
theorem billAt4Block0 : List.map (bill4) [0,1] = (wild5.drop 0).take 2 := by decide +kernel
theorem billAt4Block1 : List.map (bill4) [2,3] = (wild5.drop 2).take 2 := by decide +kernel
theorem billAt4Block2 : List.map (bill4) [4,5] = (wild5.drop 4).take 2 := by decide +kernel
theorem billAt4Block3 : List.map (bill4) [6,7] = (wild5.drop 6).take 2 := by decide +kernel
theorem billAt4Block4 : List.map (bill4) [8,9] = (wild5.drop 8).take 2 := by decide +kernel
theorem billAt4Block5 : List.map (bill4) [10,11] = (wild5.drop 10).take 2 := by decide +kernel
theorem billAt4Block6 : List.map (bill4) [12,13] = (wild5.drop 12).take 2 := by decide +kernel
theorem billAt4Block7 : List.map (bill4) [14,15] = (wild5.drop 14).take 2 := by decide +kernel
theorem billAt4Block8 : List.map (bill4) [16] = (wild5.drop 16).take 1 := by decide +kernel
theorem billAt4 : (List.range (s.q+1)).map (bill4) = wild5 := by
  rw [show List.range (s.q+1) = ([0,1] ++ [2,3] ++ [4,5] ++ [6,7] ++ [8,9] ++ [10,11] ++ [12,13] ++ [14,15] ++ [16]) by decide +kernel]
  simp only [List.map_append,billAt4Block0,billAt4Block1,billAt4Block2,billAt4Block3,billAt4Block4,billAt4Block5,billAt4Block6,billAt4Block7,billAt4Block8]
  decide +kernel
theorem h5 : Saved s 5 w5 d5 :=
  pinned (advance h4 (by decide) rows4) fineAt4 lowAt4 billAt4
#print axioms h5
