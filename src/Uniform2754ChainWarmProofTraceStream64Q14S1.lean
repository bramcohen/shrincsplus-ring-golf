import Uniform2754ChainWarmProofTraceStream64Q14S0
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream64Q14
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def cached1Grid : Proposal.Grid := eval% Proposal.stageGrid 64 14 1 62889912767650867644102414 1 cached0Grid
def cached1 : Bank := Proposal.retrieve cached1Grid
def r1 := patch s.q (s.rank 1 w1) cached1
def w2 := clip s.late r1
def kept1 := [24364831715088999129204579621675181159915459475498482,3359632357875641918864353573593489833154796370315445,82550940455708755477101224972082950997490364755015,445380434427935028877805219134748445645132119955,1187436566889538862239287308709678223346615046,1942741200378788115541952566435967353522844,2147239622792320359672207267837766168279,1684173481328690710746988781501202361,960234623505353500510523983800114,390832640932784978590587904070,0,0,0,0,0]
def low1 := [1071640160698612780149982024,882446501678618952476061339,1010655566558570068224416767,1160382708810898029781445997,1732540072883999460006217980,941722220909566746690721529,997450115052056366741678834,437858115279234336793645928,322670959290470449323819914,69646261146376814476291648,0,0,0,0,0]
def wild2 := [3594896061196052025913649438729421932,1930702808211834281464234198491256773,334102556599539646350978489168915364,68383963882496900519870957172537874,12759529996485699609955775804595168,1712018896627991011093010346374860,160541373539570723739534604023274,10392314806074885476278616070969,444141175110822333723108061015,11147849252255696273515121521,116538647843571701735964789,54792961764336321017907,17311080398205362916,3300615326769221,287289462267]
def bill1 := pin s 1 w1 r1 d1 kept1 low1
def d2 := cache bill1 s.q wild2

theorem check1L0 : List.all [0] (part s 1 w1 cached1) = true := by decide +kernel
theorem check1L1 : List.all [1] (part s 1 w1 cached1) = true := by decide +kernel
theorem check1L2 : List.all [2] (part s 1 w1 cached1) = true := by decide +kernel
theorem check1L3 : List.all [3] (part s 1 w1 cached1) = true := by decide +kernel
theorem check1L4 : List.all [4] (part s 1 w1 cached1) = true := by decide +kernel
theorem check1L5 : List.all [5] (part s 1 w1 cached1) = true := by decide +kernel
theorem check1L6 : List.all [6] (part s 1 w1 cached1) = true := by decide +kernel
theorem check1L7 : List.all [7] (part s 1 w1 cached1) = true := by decide +kernel
theorem check1L8 : List.all [8] (part s 1 w1 cached1) = true := by decide +kernel
theorem check1L9 : List.all [9] (part s 1 w1 cached1) = true := by decide +kernel
theorem check1L10 : List.all [10] (part s 1 w1 cached1) = true := by decide +kernel
theorem check1L11 : List.all [11] (part s 1 w1 cached1) = true := by decide +kernel
theorem check1L12 : List.all [12] (part s 1 w1 cached1) = true := by decide +kernel
theorem check1L13 : List.all [13] (part s 1 w1 cached1) = true := by decide +kernel
theorem check1L14 : List.all [14] (part s 1 w1 cached1) = true := by decide +kernel
theorem rows1 : (List.range (s.q+1)).all (part s 1 w1 cached1) = true := by
  rw [show List.range (s.q+1) = ([0] ++ [1] ++ [2] ++ [3] ++ [4] ++ [5] ++ [6] ++ [7] ++ [8] ++ [9] ++ [10] ++ [11] ++ [12] ++ [13] ++ [14]) by decide +kernel]
  simp only [List.all_append,check1L0,check1L1,check1L2,check1L3,check1L4,check1L5,check1L6,check1L7,check1L8,check1L9,check1L10,check1L11,check1L12,check1L13,check1L14,Bool.and_self]
theorem fineAt1Block0 : List.map (gross (eligible w1) s.q) [0,1] = (kept1.drop 0).take 2 := by decide +kernel
theorem fineAt1Block1 : List.map (gross (eligible w1) s.q) [2,3] = (kept1.drop 2).take 2 := by decide +kernel
theorem fineAt1Block2 : List.map (gross (eligible w1) s.q) [4,5] = (kept1.drop 4).take 2 := by decide +kernel
theorem fineAt1Block3 : List.map (gross (eligible w1) s.q) [6,7] = (kept1.drop 6).take 2 := by decide +kernel
theorem fineAt1Block4 : List.map (gross (eligible w1) s.q) [8,9] = (kept1.drop 8).take 2 := by decide +kernel
theorem fineAt1Block5 : List.map (gross (eligible w1) s.q) [10,11] = (kept1.drop 10).take 2 := by decide +kernel
theorem fineAt1Block6 : List.map (gross (eligible w1) s.q) [12,13] = (kept1.drop 12).take 2 := by decide +kernel
theorem fineAt1Block7 : List.map (gross (eligible w1) s.q) [14] = (kept1.drop 14).take 1 := by decide +kernel
theorem fineAt1 : (List.range (s.q+1)).map (gross (eligible w1) s.q) = kept1 := by
  rw [show List.range (s.q+1) = ([0,1] ++ [2,3] ++ [4,5] ++ [6,7] ++ [8,9] ++ [10,11] ++ [12,13] ++ [14]) by decide +kernel]
  simp only [List.map_append,fineAt1Block0,fineAt1Block1,fineAt1Block2,fineAt1Block3,fineAt1Block4,fineAt1Block5,fineAt1Block6,fineAt1Block7]
  decide +kernel
theorem lowAt1Block0 : List.map (gross (reject w2 r1) s.q) [0,1] = (low1.drop 0).take 2 := by decide +kernel
theorem lowAt1Block1 : List.map (gross (reject w2 r1) s.q) [2,3] = (low1.drop 2).take 2 := by decide +kernel
theorem lowAt1Block2 : List.map (gross (reject w2 r1) s.q) [4,5] = (low1.drop 4).take 2 := by decide +kernel
theorem lowAt1Block3 : List.map (gross (reject w2 r1) s.q) [6,7] = (low1.drop 6).take 2 := by decide +kernel
theorem lowAt1Block4 : List.map (gross (reject w2 r1) s.q) [8,9] = (low1.drop 8).take 2 := by decide +kernel
theorem lowAt1Block5 : List.map (gross (reject w2 r1) s.q) [10,11] = (low1.drop 10).take 2 := by decide +kernel
theorem lowAt1Block6 : List.map (gross (reject w2 r1) s.q) [12,13] = (low1.drop 12).take 2 := by decide +kernel
theorem lowAt1Block7 : List.map (gross (reject w2 r1) s.q) [14] = (low1.drop 14).take 1 := by decide +kernel
theorem lowAt1 : (List.range (s.q+1)).map (gross (reject w2 r1) s.q) = low1 := by
  rw [show List.range (s.q+1) = ([0,1] ++ [2,3] ++ [4,5] ++ [6,7] ++ [8,9] ++ [10,11] ++ [12,13] ++ [14]) by decide +kernel]
  simp only [List.map_append,lowAt1Block0,lowAt1Block1,lowAt1Block2,lowAt1Block3,lowAt1Block4,lowAt1Block5,lowAt1Block6,lowAt1Block7]
  decide +kernel
theorem billAt1Block0 : List.map (bill1) [0,1] = (wild2.drop 0).take 2 := by decide +kernel
theorem billAt1Block1 : List.map (bill1) [2,3] = (wild2.drop 2).take 2 := by decide +kernel
theorem billAt1Block2 : List.map (bill1) [4,5] = (wild2.drop 4).take 2 := by decide +kernel
theorem billAt1Block3 : List.map (bill1) [6,7] = (wild2.drop 6).take 2 := by decide +kernel
theorem billAt1Block4 : List.map (bill1) [8,9] = (wild2.drop 8).take 2 := by decide +kernel
theorem billAt1Block5 : List.map (bill1) [10,11] = (wild2.drop 10).take 2 := by decide +kernel
theorem billAt1Block6 : List.map (bill1) [12,13] = (wild2.drop 12).take 2 := by decide +kernel
theorem billAt1Block7 : List.map (bill1) [14] = (wild2.drop 14).take 1 := by decide +kernel
theorem billAt1 : (List.range (s.q+1)).map (bill1) = wild2 := by
  rw [show List.range (s.q+1) = ([0,1] ++ [2,3] ++ [4,5] ++ [6,7] ++ [8,9] ++ [10,11] ++ [12,13] ++ [14]) by decide +kernel]
  simp only [List.map_append,billAt1Block0,billAt1Block1,billAt1Block2,billAt1Block3,billAt1Block4,billAt1Block5,billAt1Block6,billAt1Block7]
  decide +kernel
theorem h2 : Saved s 2 w2 d2 :=
  pinned (advance h1 (by decide) rows1) fineAt1 lowAt1 billAt1
#print axioms h2
