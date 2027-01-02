import Uniform2754ChainWarmProofTraceStream16Q13S4
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream16Q13
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached5Grid : Proposal.Grid := eval% Proposal.stageGrid 16 13 1 768205702724696430747035 5 cached4Grid
def cached5 : Bank := Proposal.retrieve cached5Grid
def r5 := patch s.q (s.rank 5 w5) cached5
def w6 := clip s.late r5
def kept5 : List Nat := eval% b90List "%]S.<,5NC23.tPx13g6LGf~AkkCLuoCza)6`}lihZ@*O~tKR4kHdI2J0*J2$U|8N@~LQ^vrT2cEkvCq$</kjl~,t4Ig',a8t'*NtexdB~$L*&ZGJc_Qhu/.QFg~0S|UES}gB*Wo?_]~iI9oyEHFp@]'I~~~~~~"
def low5 : List Nat := eval% b90List "%Nk@Ub,U2>Gy${~%}YyBwjJ.Z5.4)~$y.|#AjZV(AC^l~$7.5x&DS9}s4Qo~ov{Qhf#gL$0vz~DMH}]K.MV1s>J~.c3T_[C^b<R&f~)'7.7aC3?&X_~=jfG=xL'[]~q/E(zGrb~~~~"
def wild6 : List Nat := eval% b90List "$IL4Va*opr`B;])~>u<?1twK5'7iSs~%}vEC,YHnS*f*`~$9XOlm&6B3Q0y/~p0&'Nv$^*C8.g~DOfn3mF|C$Q33~.cF`E;Xg<whrp~)(KtWTA[D*9P~BM&OqcOiv4~/6^ja)I;q~,]9LS91r~?DNNDS~RFz2~GX"
def bill5 := pin s 5 w5 r5 d5 kept5 low5
def d6 := cache bill5 s.q wild6
theorem fineAt5 : (List.range (s.q+1)).map (gross (eligible w5) s.q) = kept5 := by decide +kernel
theorem h6 : Saved s 6 w6 d6 :=
  stepSaved cached5 low5 wild6 h5 fineAt5 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h6
