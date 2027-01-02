import Uniform2754ChainWarmProofTraceStreamFast
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream64Q16
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def s : Setup := ⟨64,16,1,122362323676743858473291740,Cube64B1.data,Cube16B7.data⟩
def w0 := s.state 0
def wild0 := [0,0,0,0,0,0,18181686633193514985095602,1738024500286432175583297,69603293603898504674426359,3609632552196981084572201,23923720381613728858652676,38008972907648279792166549,6787052872716541867185692,2089291201015121478884,446347285098613999,59167998907508,3668346651]
def d0 := cache (s.old 0) s.q wild0
theorem h0 : Saved s 0 w0 d0 := initial (by decide +kernel)
def cached0Grid : Proposal.Grid := eval% Proposal.stageGrid 64 16 1 122362323676743858473291740 0 []
def cached0 : Bank := Proposal.retrieve cached0Grid
def r0 := patch s.q (s.rank 0 w0) cached0
def w1 := clip s.late r0
def kept0 := [15864924094826998054781459930446806804547988780098781421,3941298661422287877400601312533212213334937325960668128,112862196776981856186957194469960347603392860164800389,960088426161170956094542945477042714064891953958206,4247721618355676774554751121082498080903098086824,12176211742714335978916026686473547662916470500,24910710762520033727424751780392100176304207,38185951185420399229180813398052765336306,44986125783028160580854213594187335745,41205638834863416414704087854185534,29393485086018187719867124231779,16170254642273991434182148475,0,0,0,0,0]
def low0 := [25556199025335544170235204,91370095740088595076054400,182146948615705413854638963,747106070000936621144826984,72228707308270654876478219,191146380131891011943884444,125103341420445378188142910,180365662071276813585541513,15398717571272218671675558,13629862831190756216177151,0,0,0,0,0,0,0]
def wild1 := [284026818036695969270095397116898947656,392290293441125304550457324335250148705,241034598933966512177242326123536064942,86789332119246582491830243050114413906,20315019016413433913275323978219130668,3241800082133241559349756615422422155,359113322714383607851270884797472320,27405033332169848737556075784078304,1376754963855751967867087863753038,40370091579455758249776415389863,502175568322334470637077843487,333176299530530210105650988,165284357283408252631047,59454326251363752570,14660430566687732,2218446434005,155448704]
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
theorem rows0 : (List.range (s.q+1)).all (part s 0 w0 cached0) = true := by
  rw [show List.range (s.q+1) = ([0] ++ [1] ++ [2] ++ [3] ++ [4] ++ [5] ++ [6] ++ [7] ++ [8] ++ [9] ++ [10] ++ [11] ++ [12] ++ [13] ++ [14] ++ [15] ++ [16]) by decide +kernel]
  simp only [List.all_append,check0L0,check0L1,check0L2,check0L3,check0L4,check0L5,check0L6,check0L7,check0L8,check0L9,check0L10,check0L11,check0L12,check0L13,check0L14,check0L15,check0L16,Bool.and_self]
theorem fineAt0Block0 : List.map (gross (eligible w0) s.q) [0,1] = (kept0.drop 0).take 2 := by decide +kernel
theorem fineAt0Block1 : List.map (gross (eligible w0) s.q) [2,3] = (kept0.drop 2).take 2 := by decide +kernel
theorem fineAt0Block2 : List.map (gross (eligible w0) s.q) [4,5] = (kept0.drop 4).take 2 := by decide +kernel
theorem fineAt0Block3 : List.map (gross (eligible w0) s.q) [6,7] = (kept0.drop 6).take 2 := by decide +kernel
theorem fineAt0Block4 : List.map (gross (eligible w0) s.q) [8,9] = (kept0.drop 8).take 2 := by decide +kernel
theorem fineAt0Block5 : List.map (gross (eligible w0) s.q) [10,11] = (kept0.drop 10).take 2 := by decide +kernel
theorem fineAt0Block6 : List.map (gross (eligible w0) s.q) [12,13] = (kept0.drop 12).take 2 := by decide +kernel
theorem fineAt0Block7 : List.map (gross (eligible w0) s.q) [14,15] = (kept0.drop 14).take 2 := by decide +kernel
theorem fineAt0Block8 : List.map (gross (eligible w0) s.q) [16] = (kept0.drop 16).take 1 := by decide +kernel
theorem fineAt0 : (List.range (s.q+1)).map (gross (eligible w0) s.q) = kept0 := by
  rw [show List.range (s.q+1) = ([0,1] ++ [2,3] ++ [4,5] ++ [6,7] ++ [8,9] ++ [10,11] ++ [12,13] ++ [14,15] ++ [16]) by decide +kernel]
  simp only [List.map_append,fineAt0Block0,fineAt0Block1,fineAt0Block2,fineAt0Block3,fineAt0Block4,fineAt0Block5,fineAt0Block6,fineAt0Block7,fineAt0Block8]
  decide +kernel
theorem lowAt0Block0 : List.map (gross (reject w1 r0) s.q) [0,1] = (low0.drop 0).take 2 := by decide +kernel
theorem lowAt0Block1 : List.map (gross (reject w1 r0) s.q) [2,3] = (low0.drop 2).take 2 := by decide +kernel
theorem lowAt0Block2 : List.map (gross (reject w1 r0) s.q) [4,5] = (low0.drop 4).take 2 := by decide +kernel
theorem lowAt0Block3 : List.map (gross (reject w1 r0) s.q) [6,7] = (low0.drop 6).take 2 := by decide +kernel
theorem lowAt0Block4 : List.map (gross (reject w1 r0) s.q) [8,9] = (low0.drop 8).take 2 := by decide +kernel
theorem lowAt0Block5 : List.map (gross (reject w1 r0) s.q) [10,11] = (low0.drop 10).take 2 := by decide +kernel
theorem lowAt0Block6 : List.map (gross (reject w1 r0) s.q) [12,13] = (low0.drop 12).take 2 := by decide +kernel
theorem lowAt0Block7 : List.map (gross (reject w1 r0) s.q) [14,15] = (low0.drop 14).take 2 := by decide +kernel
theorem lowAt0Block8 : List.map (gross (reject w1 r0) s.q) [16] = (low0.drop 16).take 1 := by decide +kernel
theorem lowAt0 : (List.range (s.q+1)).map (gross (reject w1 r0) s.q) = low0 := by
  rw [show List.range (s.q+1) = ([0,1] ++ [2,3] ++ [4,5] ++ [6,7] ++ [8,9] ++ [10,11] ++ [12,13] ++ [14,15] ++ [16]) by decide +kernel]
  simp only [List.map_append,lowAt0Block0,lowAt0Block1,lowAt0Block2,lowAt0Block3,lowAt0Block4,lowAt0Block5,lowAt0Block6,lowAt0Block7,lowAt0Block8]
  decide +kernel
theorem billAt0Block0 : List.map (bill0) [0,1] = (wild1.drop 0).take 2 := by decide +kernel
theorem billAt0Block1 : List.map (bill0) [2,3] = (wild1.drop 2).take 2 := by decide +kernel
theorem billAt0Block2 : List.map (bill0) [4,5] = (wild1.drop 4).take 2 := by decide +kernel
theorem billAt0Block3 : List.map (bill0) [6,7] = (wild1.drop 6).take 2 := by decide +kernel
theorem billAt0Block4 : List.map (bill0) [8,9] = (wild1.drop 8).take 2 := by decide +kernel
theorem billAt0Block5 : List.map (bill0) [10,11] = (wild1.drop 10).take 2 := by decide +kernel
theorem billAt0Block6 : List.map (bill0) [12,13] = (wild1.drop 12).take 2 := by decide +kernel
theorem billAt0Block7 : List.map (bill0) [14,15] = (wild1.drop 14).take 2 := by decide +kernel
theorem billAt0Block8 : List.map (bill0) [16] = (wild1.drop 16).take 1 := by decide +kernel
theorem billAt0 : (List.range (s.q+1)).map (bill0) = wild1 := by
  rw [show List.range (s.q+1) = ([0,1] ++ [2,3] ++ [4,5] ++ [6,7] ++ [8,9] ++ [10,11] ++ [12,13] ++ [14,15] ++ [16]) by decide +kernel]
  simp only [List.map_append,billAt0Block0,billAt0Block1,billAt0Block2,billAt0Block3,billAt0Block4,billAt0Block5,billAt0Block6,billAt0Block7,billAt0Block8]
  decide +kernel
theorem h1 : Saved s 1 w1 d1 :=
  pinned (advance h0 (by decide) rows0) fineAt0 lowAt0 billAt0
#print axioms h1
