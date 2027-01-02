import Uniform2754ChainWarmProofTraceStreamFast
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream32Q14
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def s : Setup := ⟨32,14,1,1973034496424497208821206,Cube32B1.data,Cube16B7.data⟩
def w0 := s.state 0
def wild0 := [0,0,0,0,0,0,0,0,0,0,0,0,1327731366766701201859031,427919194394433071300781,60960879404808938738]
def d0 := cache (s.old 0) s.q wild0
theorem h0 : Saved s 0 w0 d0 := initial (by decide +kernel)
def cached0Grid : Proposal.Grid := eval% Proposal.stageGrid 32 14 1 1973034496424497208821206 0 []
def cached0 : Bank := Proposal.retrieve cached0Grid
def r0 := patch s.q (s.rank 0 w0) cached0
def w1 := clip s.late r0
def kept0 := [33025697579751977177112935526244274507429387615137485855,10685340552475080392518092064111648619844172589888829858,396392522896387855430535656200164442141412349423321859,5329715237322238023129112376081277135597161684099015,38679573323506514397636313053070088804555407949665,182049023803454493211580255720922539906818439908,604521152490473047780126910859402886632358435,1475671072679273976177851864968536531173372,2696533959998560780485330081948722691845,3698462018183435599990870550272391162,3765109747772155605371481131620296,2766765725324574731147816007754,1388680783595928644039301935,0,0]
def low0 := [0,0,0,0,0,0,0,0,609016136881777158446734,73339243394425728323279,0,0,0,0,0]
def wild1 := [20378929965475625181335679789123084961,32097140149206399184979914249048662869,22556646207777348528261977255342970794,9321057721055372936073316439119885417,2511874003720896093189585130506556022,462206837065724752575322339030049419,58906671685714929027711386026644228,5127180126340250624475273684035182,288910804601033249253760750912573,9262507178587262354006956425620,120722699141080187144555796834,50300665176430292458835767,14096960257419150509445,2386377251794419398,184577413680128]
def bill0 := pin s 0 w0 r0 d0 kept0 low0
def d1 := cache bill0 s.q wild1

theorem rows0 : (List.range (s.q+1)).all (part s 0 w0 cached0) = true := by
  rw [show List.range (s.q+1) = ([0] ++ ([1] ++ ([2] ++ ([3] ++ ([4] ++ ([5] ++ ([6] ++ ([7] ++ ([8] ++ ([9] ++ ([10] ++ ([11] ++ ([12] ++ ([13] ++ ([14]))))))))))))))) by decide +kernel]
  iterate 14 refine allChunk (by decide +kernel) ?_
  decide +kernel
theorem fineAt0 : (List.range (s.q+1)).map (gross (eligible w0) s.q) = kept0 := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12,13] ++ ([14])))))))) by decide +kernel]
  iterate 7 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem lowAt0 : (List.range (s.q+1)).map (gross (reject w1 r0) s.q) = low0 := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12,13] ++ ([14])))))))) by decide +kernel]
  iterate 7 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem billAt0 : (List.range (s.q+1)).map (bill0) = wild1 := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12,13] ++ ([14])))))))) by decide +kernel]
  iterate 7 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem h1 : Saved s 1 w1 d1 :=
  pinned (advance h0 (by decide) rows0) fineAt0 lowAt0 billAt0
#print axioms h1
