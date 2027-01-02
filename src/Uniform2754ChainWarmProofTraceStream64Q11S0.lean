import Uniform2754ChainWarmProofTraceStreamFast
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream64Q11
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def s : Setup := ⟨64,11,1,39449749443630244342284215,Cube64B1.data,Cube16B7.data⟩
def w0 := s.state 0
def wild0 : List Nat := eval% b90List "~~~~~~~~~~~0.;BhVu3V873T"
def d0 := cache (s.old 0) s.q wild0
theorem h0 : Saved s 0 w0 d0 := initial (by decide +kernel)
def cached0Grid : Proposal.Grid := eval% Proposal.stageGrid 64 11 1 39449749443630244342284215 0 []
def cached0 : Bank := Proposal.retrieve cached0Grid
def r0 := patch s.q (s.rank 0 w0) cached0
def w1 := clip s.late r0
def kept0 : List Nat := eval% b90List "$tU)LkJG62|JE|KZXkl6lYfN0Tk*K~Eb}S%6{6;|=Qz=GK.PLn{DG8407F~mK;v;wT2c}6-}JF4SG2F?ynO/=N~HpP6cI^8,7H`/d&ZU@a+u;jmeJ~,J/yo79@(7R5Z9[]Rqb/^m?h}~$IrZ?@CH`ws=yBQL6Y-X7j&'~0#UgcnUcRc,T%S/rsP@LYF~t}kawt)4dqHw>Zhe'm.=~&n9Fpp^q8'R-LjCCG'-~-_9Q,fWBJq%E`)ohY~4ZHFPh`kIBH@PY,~"
def low0 : List Nat := eval% b90List "~~~~~~~~~:y`5SxJV3{D*}~~"
def wild1 : List Nat := eval% b90List "&U*Di,[6j))0J:bQh9w~'slGXx)J-a(yB}^jXuu~%|p{/o+OdvV)mMI)l>M~$)AL5Kt`@`OpZsl=TiT~9KT2tgaI^DmNLk(jh3~&V2*''SAjb7,hG2*+m~FKE>T|/m+^LUFxz?V~%bMTY[,{D6?9BKoAV~/,Iz[Y,a[yE810f3~BU&cF-Px/al|P{#~E6p=n|^dioY53*~Bvb;pCqTf01v"
def bill0 := pin s 0 w0 r0 d0 kept0 low0
def d1 := cache bill0 s.q wild1
theorem fineAt0 : (List.range (s.q+1)).map (gross (eligible w0) s.q) = kept0 := by decide +kernel
theorem h1 : Saved s 1 w1 d1 :=
  stepSaved cached0 low0 wild1 h0 fineAt0 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h1
