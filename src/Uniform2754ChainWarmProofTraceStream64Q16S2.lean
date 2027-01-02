import Uniform2754ChainWarmProofTraceStream64Q16S1
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream64Q16
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached2Grid : Proposal.Grid := eval% Proposal.stageGrid 64 16 1 122362323676743858473291740 2 cached1Grid
def cached2 : Bank := Proposal.retrieve cached2Grid
def r2 := patch s.q (s.rank 2 w2) cached2
def w3 := clip s.late r2
def kept2 : List Nat := eval% b90List ")%S+OrZdbC9)vhr`}Ws.HZc(7@~i<9Uvj?N;zW<+Dqm020h90t4I~%*w+xGQ$jBk'N2>'6*`Q6O;iq~$;0K1PA`[jvl)_@i]YZ#U].`~EcW8:9jZ,+$a]r[GJraU3k~)>&LNQ1A;MvkW=|4q$a3f~ll&[NO>nBm[),T#g8TQ~)`a?|lk]O:e(]d12Wq~M2a%>`as>`g`.0ft~${I1Q]D}/+GhVP1~~~~~~~"
def low2 : List Nat := eval% b90List "(G'1{B]6^ouMH#b~)4SwrzPydJX{%&g~'|<4x[|tXRm^x99~&bXRWiCtY]RR@tG~&R`Lu,y?nfQ'AhX~%Q@U,{TvLc|YdG7~$ds#=IZ#=E5H5Ma~z3(.&U'l6$]JCs~9d>5^[sgMoTm}O~9/7Gm/K[A<H}p~~~~~~~"
def wild3 : List Nat := eval% b90List "%DVup=;}qH<8`5Z0`ID~pm#XHi/+'mDFY$nV^z~)9{adVx:|F.:KojvSg~Shk#X(&S6Y]@u)8hd~*,g[ic_AC5cS)>60X~wsXtqinVm>Y]g7@C~*iZeG'x[1%Kj;H|l~QZLUp)Z&S^ZjonP~%1U1bMQyl0ZgnT/~'ODPEppJv3jYCo~'%KWA%t6J?(+)~:BhZq(Y{6mv~$&[ne+Iuon~&/7^C2c`~)JTIJ?~+.cl~'i"
def bill2 := pin s 2 w2 r2 d2 kept2 low2
def d3 := cache bill2 s.q wild3
theorem fineAt2 : (List.range (s.q+1)).map (gross (eligible w2) s.q) = kept2 := by decide +kernel
theorem h3 : Saved s 3 w3 d3 :=
  stepSaved cached2 low2 wild3 h2 fineAt2 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h3
