import Uniform2754ChainWarmProofTraceStream64Q15S4
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream64Q15
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached5Grid : Proposal.Grid := eval% Proposal.stageGrid 64 15 1 84937601335907991607772120 5 cached4Grid
def cached5 : Bank := Proposal.retrieve cached5Grid
def r5 := patch s.q (s.rank 5 w5) cached5
def w6 := clip s.late r5
def kept5 : List Nat := eval% b90List "690?oZY|p3vX>GnHT`|q-~%V>b8-eBY9^vxQT0v45V}~*4t+ZucbGyx_N9R9VHG7~':w9PT+hnIsU;wP,:lN~$8k(#&3*73*:v[P%[^~6}<P*Kh-.x>WrCVr~%8+nY@5,S2lJXWw~~~~~~~~~"
def low5 : List Nat := eval% b90List "%IotX?m|]oGew2V~%kU/l34wjB-,$@[~$qIaq1<yu/e/0no~$9xXb$9CBW9;v@W~cg>us<HOzV[vJl~2q,m^UnpCn?1Hg~6:2oJ)_xVqO8>~$`qLP}u3Q@xo~,_yhc9XHLy~K)ogXwJM~~~~~~"
def wild6 : List Nat := eval% b90List "'$T#)HJrf-0RT,[~&ApeGiMM:SmYk=#~$v).px@f1B^iuWQ~$:3ky#_{1P2wa%v~ch11o]Rl+mz1#7~2q/eYY'$[T?911~6:AUU7(psV9up~$aeVJ3>apGQe~/{/9b_^Q9J~*qF0mSC8:~*(]N7I-&~D`hg9C~$<,:'~%{0~)~%"
def bill5 := pin s 5 w5 r5 d5 kept5 low5
def d6 := cache bill5 s.q wild6
theorem fineAt5 : (List.range (s.q+1)).map (gross (eligible w5) s.q) = kept5 := by decide +kernel
theorem h6 : Saved s 6 w6 d6 :=
  stepSaved cached5 low5 wild6 h5 fineAt5 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h6
