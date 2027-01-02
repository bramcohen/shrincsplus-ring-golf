import Uniform2754ChainWarmProofTraceStreamFast
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream64Q19
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def s : Setup := ⟨64,19,1719,519285224570545157224967746,Cube64B1.data,Cube16B7.data⟩
def w0 := s.state 0
def wild0 := [78436156866801844113695774,116043070457147341956114389,68441133409434700014058408,24868541356824653636051804,6298123738510730463782543,514303231332184943470187221,68979354285457249589439365,7254465321396184921216780,121326719069765478800761422,7198047813871259615067567,33564295278683793965966776,53921540440481664963235098,187921465528507211409890458,101201356948332621692047,43228415541974087037,14322588569911502,3551225203667,620418016,68144,4]
def d0 := cache (s.old 0) s.q wild0
theorem h0 : Saved s 0 w0 d0 := initial (by decide +kernel)
def cached0Grid : Proposal.Grid := eval% Proposal.stageGrid 64 19 1719 519285224570545157224967746 0 []
def cached0 : Bank := Proposal.retrieve cached0Grid
def r0 := patch s.q (s.rank 0 w0) cached0
def w1 := clip s.late r0
def kept0 := [19834516249877921653734524794743318950869617597458301850,5388031582977462471808919642666669594245302289642928835,168573628074647721971414595805045367046122812839680096,1699285929863291534274344899076692969139073665353522,9165631582552862613275568689330237413902737126874,32685751112424513923174533427645001552837344090,84871709471364057256363099922932195106160248,168830608412130125837618945784680258993390,264870853350211524381258754408572298882,333296758390092787866588649877551231,339421123710975877873278092595396,280548042654077550271535205691,0,0,0,0,0,0,0,0]
def low0 := [780626020386713328714849668,520377060988124970941919095,884046801636410749953602280,2958024722788390579121440524,303752327840080135431835389,1030198230806088386408679407,220967683001776574103044686,911646700641866766523325720,646393565204892366053672645,12236454272928663505393997,0,0,0,0,0,0,0,0,0,0]
def wild1 := [2997091273418534915671363503189579931530,4147753804044832984789619008864971705446,2553600777315715240643774450561117305837,921262590984398958162460048349977107323,216033630903862367821941578076062476570,34530569441783614460565066017871670241,3831118552056784343843262008846266360,292897330413270911440263775377071250,14757800825829569543807942951175286,435420031286750113544651901063323,5509736437609020175578273688374,5397263876797550862832691092,4221081113903828358482277,2620439411175513308615,1275480546010252297,476576195236531,132015728290,25549310,3086,2]
def bill0 := pin s 0 w0 r0 d0 kept0 low0
def d1 := cache bill0 s.q wild1

theorem check0L0 : List.all [0] (part s 0 w0 cached0) = true := by decide +kernel
theorem check0L1 : List.all [1] (part s 0 w0 cached0) = true := by decide +kernel
theorem check0L2 : List.all [2] (part s 0 w0 cached0) = true := by decide +kernel
theorem check0L3 : List.all [3] (part s 0 w0 cached0) = true := by decide +kernel
theorem check0L4 : List.all [4] (part s 0 w0 cached0) = true := by decide +kernel
theorem check0L5 : List.all [5] (part s 0 w0 cached0) = true := by decide +kernel
theorem check0L6 : List.all [6] (part s 0 w0 cached0) = true := by decide +kernel
theorem check0L7 : List.all [7] (part s 0 w0 cached0) = true := by decide +kernel
theorem check0L8 : List.all [8] (part s 0 w0 cached0) = true := by decide +kernel
theorem check0L9 : List.all [9] (part s 0 w0 cached0) = true := by decide +kernel
theorem check0L10 : List.all [10] (part s 0 w0 cached0) = true := by decide +kernel
theorem check0L11 : List.all [11] (part s 0 w0 cached0) = true := by decide +kernel
theorem check0L12 : List.all [12] (part s 0 w0 cached0) = true := by decide +kernel
theorem check0L13 : List.all [13] (part s 0 w0 cached0) = true := by decide +kernel
theorem check0L14 : List.all [14] (part s 0 w0 cached0) = true := by decide +kernel
theorem check0L15 : List.all [15] (part s 0 w0 cached0) = true := by decide +kernel
theorem check0L16 : List.all [16] (part s 0 w0 cached0) = true := by decide +kernel
theorem check0L17 : List.all [17] (part s 0 w0 cached0) = true := by decide +kernel
theorem check0L18 : List.all [18] (part s 0 w0 cached0) = true := by decide +kernel
theorem check0L19 : List.all [19] (part s 0 w0 cached0) = true := by decide +kernel
theorem rows0 : (List.range (s.q+1)).all (part s 0 w0 cached0) = true := by
  rw [show List.range (s.q+1) = ([0] ++ [1] ++ [2] ++ [3] ++ [4] ++ [5] ++ [6] ++ [7] ++ [8] ++ [9] ++ [10] ++ [11] ++ [12] ++ [13] ++ [14] ++ [15] ++ [16] ++ [17] ++ [18] ++ [19]) by decide +kernel]
  simp only [List.all_append,check0L0,check0L1,check0L2,check0L3,check0L4,check0L5,check0L6,check0L7,check0L8,check0L9,check0L10,check0L11,check0L12,check0L13,check0L14,check0L15,check0L16,check0L17,check0L18,check0L19,Bool.and_self]
theorem fineAt0Block0 : List.map (gross (eligible w0) s.q) [0,1] = (kept0.drop 0).take 2 := by decide +kernel
theorem fineAt0Block1 : List.map (gross (eligible w0) s.q) [2,3] = (kept0.drop 2).take 2 := by decide +kernel
theorem fineAt0Block2 : List.map (gross (eligible w0) s.q) [4,5] = (kept0.drop 4).take 2 := by decide +kernel
theorem fineAt0Block3 : List.map (gross (eligible w0) s.q) [6,7] = (kept0.drop 6).take 2 := by decide +kernel
theorem fineAt0Block4 : List.map (gross (eligible w0) s.q) [8,9] = (kept0.drop 8).take 2 := by decide +kernel
theorem fineAt0Block5 : List.map (gross (eligible w0) s.q) [10,11] = (kept0.drop 10).take 2 := by decide +kernel
theorem fineAt0Block6 : List.map (gross (eligible w0) s.q) [12,13] = (kept0.drop 12).take 2 := by decide +kernel
theorem fineAt0Block7 : List.map (gross (eligible w0) s.q) [14,15] = (kept0.drop 14).take 2 := by decide +kernel
theorem fineAt0Block8 : List.map (gross (eligible w0) s.q) [16,17] = (kept0.drop 16).take 2 := by decide +kernel
theorem fineAt0Block9 : List.map (gross (eligible w0) s.q) [18,19] = (kept0.drop 18).take 2 := by decide +kernel
theorem fineAt0 : (List.range (s.q+1)).map (gross (eligible w0) s.q) = kept0 := by
  rw [show List.range (s.q+1) = ([0,1] ++ [2,3] ++ [4,5] ++ [6,7] ++ [8,9] ++ [10,11] ++ [12,13] ++ [14,15] ++ [16,17] ++ [18,19]) by decide +kernel]
  simp only [List.map_append,fineAt0Block0,fineAt0Block1,fineAt0Block2,fineAt0Block3,fineAt0Block4,fineAt0Block5,fineAt0Block6,fineAt0Block7,fineAt0Block8,fineAt0Block9]
  decide +kernel
theorem lowAt0Block0 : List.map (gross (reject w1 r0) s.q) [0,1] = (low0.drop 0).take 2 := by decide +kernel
theorem lowAt0Block1 : List.map (gross (reject w1 r0) s.q) [2,3] = (low0.drop 2).take 2 := by decide +kernel
theorem lowAt0Block2 : List.map (gross (reject w1 r0) s.q) [4,5] = (low0.drop 4).take 2 := by decide +kernel
theorem lowAt0Block3 : List.map (gross (reject w1 r0) s.q) [6,7] = (low0.drop 6).take 2 := by decide +kernel
theorem lowAt0Block4 : List.map (gross (reject w1 r0) s.q) [8,9] = (low0.drop 8).take 2 := by decide +kernel
theorem lowAt0Block5 : List.map (gross (reject w1 r0) s.q) [10,11] = (low0.drop 10).take 2 := by decide +kernel
theorem lowAt0Block6 : List.map (gross (reject w1 r0) s.q) [12,13] = (low0.drop 12).take 2 := by decide +kernel
theorem lowAt0Block7 : List.map (gross (reject w1 r0) s.q) [14,15] = (low0.drop 14).take 2 := by decide +kernel
theorem lowAt0Block8 : List.map (gross (reject w1 r0) s.q) [16,17] = (low0.drop 16).take 2 := by decide +kernel
theorem lowAt0Block9 : List.map (gross (reject w1 r0) s.q) [18,19] = (low0.drop 18).take 2 := by decide +kernel
theorem lowAt0 : (List.range (s.q+1)).map (gross (reject w1 r0) s.q) = low0 := by
  rw [show List.range (s.q+1) = ([0,1] ++ [2,3] ++ [4,5] ++ [6,7] ++ [8,9] ++ [10,11] ++ [12,13] ++ [14,15] ++ [16,17] ++ [18,19]) by decide +kernel]
  simp only [List.map_append,lowAt0Block0,lowAt0Block1,lowAt0Block2,lowAt0Block3,lowAt0Block4,lowAt0Block5,lowAt0Block6,lowAt0Block7,lowAt0Block8,lowAt0Block9]
  decide +kernel
theorem billAt0Block0 : List.map (bill0) [0,1] = (wild1.drop 0).take 2 := by decide +kernel
theorem billAt0Block1 : List.map (bill0) [2,3] = (wild1.drop 2).take 2 := by decide +kernel
theorem billAt0Block2 : List.map (bill0) [4,5] = (wild1.drop 4).take 2 := by decide +kernel
theorem billAt0Block3 : List.map (bill0) [6,7] = (wild1.drop 6).take 2 := by decide +kernel
theorem billAt0Block4 : List.map (bill0) [8,9] = (wild1.drop 8).take 2 := by decide +kernel
theorem billAt0Block5 : List.map (bill0) [10,11] = (wild1.drop 10).take 2 := by decide +kernel
theorem billAt0Block6 : List.map (bill0) [12,13] = (wild1.drop 12).take 2 := by decide +kernel
theorem billAt0Block7 : List.map (bill0) [14,15] = (wild1.drop 14).take 2 := by decide +kernel
theorem billAt0Block8 : List.map (bill0) [16,17] = (wild1.drop 16).take 2 := by decide +kernel
theorem billAt0Block9 : List.map (bill0) [18,19] = (wild1.drop 18).take 2 := by decide +kernel
theorem billAt0 : (List.range (s.q+1)).map (bill0) = wild1 := by
  rw [show List.range (s.q+1) = ([0,1] ++ [2,3] ++ [4,5] ++ [6,7] ++ [8,9] ++ [10,11] ++ [12,13] ++ [14,15] ++ [16,17] ++ [18,19]) by decide +kernel]
  simp only [List.map_append,billAt0Block0,billAt0Block1,billAt0Block2,billAt0Block3,billAt0Block4,billAt0Block5,billAt0Block6,billAt0Block7,billAt0Block8,billAt0Block9]
  decide +kernel
theorem h1 : Saved s 1 w1 d1 :=
  pinned (advance h0 (by decide) rows0) fineAt0 lowAt0 billAt0
#print axioms h1
