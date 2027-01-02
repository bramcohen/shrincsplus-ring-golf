import Uniform2754ChainWarmProofTraceStream32Q14S3
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream32Q14
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def cached4Grid : Proposal.Grid := eval% Proposal.stageGrid 32 14 1 1973034496424497208821206 4 cached3Grid
def cached4 : Bank := Proposal.retrieve cached4Grid
def r4 := patch s.q (s.rank 4 w4) cached4
def w5 := clip s.late r4
def kept4 := [72825402704407710933520524975068140168279002,9481018217715268305629596506404429645412425,289386272951123540717470462765436244975179,1776655563757488350479062091970647948595,5292944117616984707310789682861337326,9588764807002501480320780637455442,11668002330375509939248225051613,10017417563964650176692963538,4125268389052296346933791,0,0,0,0,0,0]
def low4 := [149103602730841121030118331,178672685541492207636393255,142098905404722823092042205,77991042679512973406255826,82125834210172295103401938,47883878275283103534333380,21044070166336880380148419,3841403881235789398922098,5991193088326622482745,2652595855203216535,0,0,0,0,0]
def wild5 := [1195473010872601307144805156381,253804413774023441223806412292,12278639626550789129892936846,493564461182519011819903679,128487396233835648752700167,53857773317395840178164883,21602194038866762245241856,3877493698444309270424535,7530824752001672552844,41026551350325063803,403660683306410448,191450797361771,60992885325,11722787,1030]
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
theorem rows4 : (List.range (s.q+1)).all (part s 4 w4 cached4) = true := by
  rw [show List.range (s.q+1) = ([0] ++ [1] ++ [2] ++ [3] ++ [4] ++ [5] ++ [6] ++ [7] ++ [8] ++ [9] ++ [10] ++ [11] ++ [12] ++ [13] ++ [14]) by decide +kernel]
  simp only [List.all_append,check4L0,check4L1,check4L2,check4L3,check4L4,check4L5,check4L6,check4L7,check4L8,check4L9,check4L10,check4L11,check4L12,check4L13,check4L14,Bool.and_self]
theorem fineAt4Block0 : List.map (gross (eligible w4) s.q) [0,1] = (kept4.drop 0).take 2 := by decide +kernel
theorem fineAt4Block1 : List.map (gross (eligible w4) s.q) [2,3] = (kept4.drop 2).take 2 := by decide +kernel
theorem fineAt4Block2 : List.map (gross (eligible w4) s.q) [4,5] = (kept4.drop 4).take 2 := by decide +kernel
theorem fineAt4Block3 : List.map (gross (eligible w4) s.q) [6,7] = (kept4.drop 6).take 2 := by decide +kernel
theorem fineAt4Block4 : List.map (gross (eligible w4) s.q) [8,9] = (kept4.drop 8).take 2 := by decide +kernel
theorem fineAt4Block5 : List.map (gross (eligible w4) s.q) [10,11] = (kept4.drop 10).take 2 := by decide +kernel
theorem fineAt4Block6 : List.map (gross (eligible w4) s.q) [12,13] = (kept4.drop 12).take 2 := by decide +kernel
theorem fineAt4Block7 : List.map (gross (eligible w4) s.q) [14] = (kept4.drop 14).take 1 := by decide +kernel
theorem fineAt4 : (List.range (s.q+1)).map (gross (eligible w4) s.q) = kept4 := by
  rw [show List.range (s.q+1) = ([0,1] ++ [2,3] ++ [4,5] ++ [6,7] ++ [8,9] ++ [10,11] ++ [12,13] ++ [14]) by decide +kernel]
  simp only [List.map_append,fineAt4Block0,fineAt4Block1,fineAt4Block2,fineAt4Block3,fineAt4Block4,fineAt4Block5,fineAt4Block6,fineAt4Block7]
  decide +kernel
theorem lowAt4Block0 : List.map (gross (reject w5 r4) s.q) [0,1] = (low4.drop 0).take 2 := by decide +kernel
theorem lowAt4Block1 : List.map (gross (reject w5 r4) s.q) [2,3] = (low4.drop 2).take 2 := by decide +kernel
theorem lowAt4Block2 : List.map (gross (reject w5 r4) s.q) [4,5] = (low4.drop 4).take 2 := by decide +kernel
theorem lowAt4Block3 : List.map (gross (reject w5 r4) s.q) [6,7] = (low4.drop 6).take 2 := by decide +kernel
theorem lowAt4Block4 : List.map (gross (reject w5 r4) s.q) [8,9] = (low4.drop 8).take 2 := by decide +kernel
theorem lowAt4Block5 : List.map (gross (reject w5 r4) s.q) [10,11] = (low4.drop 10).take 2 := by decide +kernel
theorem lowAt4Block6 : List.map (gross (reject w5 r4) s.q) [12,13] = (low4.drop 12).take 2 := by decide +kernel
theorem lowAt4Block7 : List.map (gross (reject w5 r4) s.q) [14] = (low4.drop 14).take 1 := by decide +kernel
theorem lowAt4 : (List.range (s.q+1)).map (gross (reject w5 r4) s.q) = low4 := by
  rw [show List.range (s.q+1) = ([0,1] ++ [2,3] ++ [4,5] ++ [6,7] ++ [8,9] ++ [10,11] ++ [12,13] ++ [14]) by decide +kernel]
  simp only [List.map_append,lowAt4Block0,lowAt4Block1,lowAt4Block2,lowAt4Block3,lowAt4Block4,lowAt4Block5,lowAt4Block6,lowAt4Block7]
  decide +kernel
theorem billAt4Block0 : List.map (bill4) [0,1] = (wild5.drop 0).take 2 := by decide +kernel
theorem billAt4Block1 : List.map (bill4) [2,3] = (wild5.drop 2).take 2 := by decide +kernel
theorem billAt4Block2 : List.map (bill4) [4,5] = (wild5.drop 4).take 2 := by decide +kernel
theorem billAt4Block3 : List.map (bill4) [6,7] = (wild5.drop 6).take 2 := by decide +kernel
theorem billAt4Block4 : List.map (bill4) [8,9] = (wild5.drop 8).take 2 := by decide +kernel
theorem billAt4Block5 : List.map (bill4) [10,11] = (wild5.drop 10).take 2 := by decide +kernel
theorem billAt4Block6 : List.map (bill4) [12,13] = (wild5.drop 12).take 2 := by decide +kernel
theorem billAt4Block7 : List.map (bill4) [14] = (wild5.drop 14).take 1 := by decide +kernel
theorem billAt4 : (List.range (s.q+1)).map (bill4) = wild5 := by
  rw [show List.range (s.q+1) = ([0,1] ++ [2,3] ++ [4,5] ++ [6,7] ++ [8,9] ++ [10,11] ++ [12,13] ++ [14]) by decide +kernel]
  simp only [List.map_append,billAt4Block0,billAt4Block1,billAt4Block2,billAt4Block3,billAt4Block4,billAt4Block5,billAt4Block6,billAt4Block7]
  decide +kernel
theorem h5 : Saved s 5 w5 d5 :=
  pinned (advance h4 (by decide) rows4) fineAt4 lowAt4 billAt4
#print axioms h5
