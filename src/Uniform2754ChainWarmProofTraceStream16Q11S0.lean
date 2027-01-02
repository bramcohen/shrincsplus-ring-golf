import Uniform2754ChainWarmProofTraceStreamFast
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream16Q11
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def s : Setup := ⟨16,11,1,491755605038913306535770,Cube16B1.data,Cube16B7.data⟩
def w0 := s.state 0
def wild0 : List Nat := eval% b90List "~~~~~~~~~~~"
def d0 := cache (s.old 0) s.q wild0
theorem h0 : Saved s 0 w0 d0 := initial (by decide +kernel)
def cached0Grid : Proposal.Grid := eval% Proposal.stageGrid 16 11 1 491755605038913306535770 0 []
def cached0 : Bank := Proposal.retrieve cached0Grid
def r0 := patch s.q (s.rank 0 w0) cached0
def w1 := clip s.late r0
def kept0 : List Nat := eval% b90List ".iJ+|Z{eh2myrb_Z&VHytF&/o$pj%~'Y@F?H*q%IA,$k3J`S*#cv/4?ijbV~6#hP.lZjM}Gj.S8.UjTw31%d,'dE~Bt0HKOk/-4Iux,*ibgp,,W_j1]5~@@CCq$&EnsKZ@fvJwp1wmWjS97~4-bK}V3$:9*>yND2ymDSI9+n`~)hmQToo<*^C.F'PSZO8bPYwA~$pIBI9W.fc8cC4qy&*:f+#D~B5;:]C)bz,wPgx[y]HSbN~&p8^hw_0BVDQMCe.=$5T~<D7]'Uuz=5Yf>yuvKI~oQJ}LtiC]IfQHsRI"
def low0 : List Nat := eval% b90List "~~~~~~~~~~~"
def wild1 : List Nat := eval% b90List "&YA,zmjr5mlqZmf>;H,~(I]@6w/i]G7Bt`r{&Rk~&]$[|7D6m3tM7L+dVWi~$I4$B(l]>cCx+rt]abL~CXZ}z@ayn_3J}j-j[x~(ZGv?^H/#`4pK/ZRy*~_Z|SqlI2Pqp2?}bIm~'em|I><:x6KF,y<-g~8R0CmR6iz{g'[rSe~Z+D7qm:-B8&w|A`~]MK<J6%43ru3Yi~N&Jbu}t'LR|k"
def bill0 := pin s 0 w0 r0 d0 kept0 low0
def d1 := cache bill0 s.q wild1
theorem fineAt0 : (List.range (s.q+1)).map (gross (eligible w0) s.q) = kept0 := by decide +kernel
theorem h1 : Saved s 1 w1 d1 :=
  stepSaved cached0 low0 wild1 h0 fineAt0 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h1
