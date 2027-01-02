import Uniform2754ChainWarmProofTraceStream64Q17S3
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream64Q17
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached4Grid : Proposal.Grid := eval% Proposal.stageGrid 64 17 1 187294221244038542761253051 4 cached3Grid
def cached4 : Bank := Proposal.retrieve cached4Grid
def r4 := patch s.q (s.rank 4 w4) cached4
def w5 := clip s.late r4
def kept4 : List Nat := eval% b90List "&y%Ew8O[PLW3LEM]S|^.wZ}~TYc1>zo:3d,EIlWo|/sOov~$XtKlX|i$M#/|PUqgmf@u%~$(dZ9|C7jZ_xRvZMk.`m6~Bxg0_U_5>WjlC`5VC0.~)_;RsjR:Uh)pM;A/{r~z>=brjO@Gw+g[Ay;~+OUYJu@DM95cE#5~~~~~~~~~~"
def low4 : List Nat := eval% b90List "*aY5aVhmdn+y)2`~*mY$hkkN-Py9[*;~'a;B]mJ]3=gy[[w~'mT`I^v{]hc>BE,~%=8nd?ylpv}_4>B~$k)THCYYX8SWC6r~N?|Y60X=TuE(.z~rl3p@CQQ98r+k~);#:Ty$^j*Q-~Clok{*Tr#2~~~~~~~~"
def wild5 : List Nat := eval% b90List "L8$?XI{yv]W5g8$I~,2{fgbR``m0vz}Ly~P5y^qw%+N2J+:<2~)3[`<uE5_4LnPpU~%ItCwLF5w&Vr(GM~$laH1bRT3S0qCk6~NMQ'|yz-/*{?[v~s`}wCs=kF8s)W~,]ASB7^AVz'S~*{.lJ}+|_bB~*@t150h2pa~S@I+YzJd~%dqisZX~-Ghw]~@,f~^~%~%"
def bill4 := pin s 4 w4 r4 d4 kept4 low4
def d5 := cache bill4 s.q wild5
theorem fineAt4 : (List.range (s.q+1)).map (gross (eligible w4) s.q) = kept4 := by decide +kernel
theorem h5 : Saved s 5 w5 d5 :=
  stepSaved cached4 low4 wild5 h4 fineAt4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h5
