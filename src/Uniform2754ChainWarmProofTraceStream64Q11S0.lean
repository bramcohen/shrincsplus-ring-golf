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

theorem rows0 : (List.range (s.q+1)).all (part s 0 w0 cached0) = true := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11])))))) by decide +kernel]
  iterate 5 refine allChunk (by decide +kernel) ?_
  decide +kernel
theorem fineAt0 : (List.range (s.q+1)).map (gross (eligible w0) s.q) = kept0 := by
  rw [show List.range (s.q+1) = ([0,1,2,3] ++ ([4,5,6,7] ++ ([8,9,10,11]))) by decide +kernel]
  iterate 2 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem lowAt0 : (List.range (s.q+1)).map (gross (reject w1 r0) s.q) = low0 := by
  rw [show List.range (s.q+1) = ([0,1,2,3] ++ ([4,5,6,7] ++ ([8,9,10,11]))) by decide +kernel]
  iterate 2 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem billAt0 : (List.range (s.q+1)).map (bill0) = wild1 := by
  rw [show List.range (s.q+1) = ([0,1,2,3] ++ ([4,5,6,7] ++ ([8,9,10,11]))) by decide +kernel]
  iterate 2 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem h1 : Saved s 1 w1 d1 :=
  pinned (advance h0 (by decide) rows0) fineAt0 lowAt0 billAt0
#print axioms h1
