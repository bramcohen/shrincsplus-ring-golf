import Uniform2754ChainWarmProofTraceStreamFast
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream64Q11
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def s : Setup := ⟨64,11,1,39449749443630244342284215,Cube64B1.data,Cube16B7.data⟩
def w0 := s.state 0
def wild0 := [0,0,0,0,0,0,0,0,0,0,0,3706952273314460550982489]
def d0 := cache (s.old 0) s.q wild0
theorem h0 : Saved s 0 w0 d0 := initial (by decide +kernel)
def cached0Grid : Proposal.Grid := eval% Proposal.stageGrid 64 11 1 39449749443630244342284215 0 []
def cached0 : Bank := Proposal.retrieve cached0Grid
def r0 := patch s.q (s.rank 0 w0) cached0
def w1 := clip s.late r0
def kept0 := [9917807107581254877248468166674395586691979435365926770,2017792525784117827032295716390549341055795068949710135,47455044302644459623691695977425724829289891801815583,271724582388219725136783149117214361349533441167189,752591010936847384084704173522271782731889630009,1269108685752595671534943196323328384565477274,1423132447356981605249505317318706939027995,1094159352284345245517583570283986358316,574110096911764659820753556147139970,197501096631256467778444620187674,40299134701232348816248980369,0]
def low0 := [0,0,0,0,0,0,0,0,0,6764717600611885222351019,0,0]
def wild1 := [533806478304422945223777418683606863,733469986616075754761716917213946671,448374706784033776507438638936939672,160665334127626929452309959325377159,37441132848076722107571487396428136,5951299289906601605513180875152493,656871192895698171415602504285171,49922997436748338350988729480251,2492273073920704766176379727256,72190035738275059620739344330,869839974492707537442363247,100164575031688892410642]
def bill0 := pin s 0 w0 r0 d0 kept0 low0
def d1 := cache bill0 s.q wild1

theorem check0L0 : List.all [0,1] (part s 0 w0 cached0) = true := by decide +kernel
theorem check0L1 : List.all [2,3] (part s 0 w0 cached0) = true := by decide +kernel
theorem check0L2 : List.all [4,5] (part s 0 w0 cached0) = true := by decide +kernel
theorem check0L3 : List.all [6,7] (part s 0 w0 cached0) = true := by decide +kernel
theorem check0L4 : List.all [8,9] (part s 0 w0 cached0) = true := by decide +kernel
theorem check0L5 : List.all [10,11] (part s 0 w0 cached0) = true := by decide +kernel
theorem rows0 : (List.range (s.q+1)).all (part s 0 w0 cached0) = true := by
  rw [show List.range (s.q+1) = ([0,1] ++ [2,3] ++ [4,5] ++ [6,7] ++ [8,9] ++ [10,11]) by decide +kernel]
  simp only [List.all_append,check0L0,check0L1,check0L2,check0L3,check0L4,check0L5,Bool.and_self]
theorem fineAt0Block0 : List.map (gross (eligible w0) s.q) [0,1,2,3] = (kept0.drop 0).take 4 := by decide +kernel
theorem fineAt0Block1 : List.map (gross (eligible w0) s.q) [4,5,6,7] = (kept0.drop 4).take 4 := by decide +kernel
theorem fineAt0Block2 : List.map (gross (eligible w0) s.q) [8,9,10,11] = (kept0.drop 8).take 4 := by decide +kernel
theorem fineAt0 : (List.range (s.q+1)).map (gross (eligible w0) s.q) = kept0 := by
  rw [show List.range (s.q+1) = ([0,1,2,3] ++ [4,5,6,7] ++ [8,9,10,11]) by decide +kernel]
  simp only [List.map_append,fineAt0Block0,fineAt0Block1,fineAt0Block2]
  decide +kernel
theorem lowAt0Block0 : List.map (gross (reject w1 r0) s.q) [0,1,2,3] = (low0.drop 0).take 4 := by decide +kernel
theorem lowAt0Block1 : List.map (gross (reject w1 r0) s.q) [4,5,6,7] = (low0.drop 4).take 4 := by decide +kernel
theorem lowAt0Block2 : List.map (gross (reject w1 r0) s.q) [8,9,10,11] = (low0.drop 8).take 4 := by decide +kernel
theorem lowAt0 : (List.range (s.q+1)).map (gross (reject w1 r0) s.q) = low0 := by
  rw [show List.range (s.q+1) = ([0,1,2,3] ++ [4,5,6,7] ++ [8,9,10,11]) by decide +kernel]
  simp only [List.map_append,lowAt0Block0,lowAt0Block1,lowAt0Block2]
  decide +kernel
theorem billAt0Block0 : List.map (bill0) [0,1,2,3] = (wild1.drop 0).take 4 := by decide +kernel
theorem billAt0Block1 : List.map (bill0) [4,5,6,7] = (wild1.drop 4).take 4 := by decide +kernel
theorem billAt0Block2 : List.map (bill0) [8,9,10,11] = (wild1.drop 8).take 4 := by decide +kernel
theorem billAt0 : (List.range (s.q+1)).map (bill0) = wild1 := by
  rw [show List.range (s.q+1) = ([0,1,2,3] ++ [4,5,6,7] ++ [8,9,10,11]) by decide +kernel]
  simp only [List.map_append,billAt0Block0,billAt0Block1,billAt0Block2]
  decide +kernel
theorem h1 : Saved s 1 w1 d1 :=
  pinned (advance h0 (by decide) rows0) fineAt0 lowAt0 billAt0
#print axioms h1
