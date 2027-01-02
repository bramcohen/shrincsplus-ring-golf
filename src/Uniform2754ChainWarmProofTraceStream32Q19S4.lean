import Uniform2754ChainWarmProofTraceStream32Q19S3
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream32Q19
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached4Grid : Proposal.Grid := eval% Proposal.stageGrid 32 19 1 17101809867907415414443072 4 cached3Grid
def cached4 : Bank := Proposal.retrieve cached4Grid
def r4 := patch s.q (s.rank 4 w4) cached4
def w5 := clip s.late r4
def kept4 : List Nat := eval% b90List ";;#a@+UCpz$D.IQo{vC99@p~&TRzUN,</5j8U,r3-q4Ff^m~-`)H2LCKC}p'[/xm-&65>?~*sWuf#?kwfTp(?lTh%LxY~%{d;iOk{8t}icVHiNxSR~cvLlG%U'Te9bG5dBSn~-a62f3izE}Hkh^6,B~$?m:@u^mm[L*-d3>~,=QX-fKU^ZM4I{~~~~~~~~~~~"
def low4 : List Nat := eval% b90List "`UsXS9-8*T>u`<~lu)c0yqifP4uZp~e%Nmb2Br`8cT2'~IbdoY^)2.Rmhaw~I^%UU18p>Q7[1m~=WCXNf0,r63-CN~.{BJ5P#u%ZwPk{~$l,4p0n#=GvI>U~$1@hO.e`I]/37~*=loCLxm-X*~~~~~~~~~~"
def wild5 : List Nat := eval% b90List "+a{c`9[WctCMy$qUQ~%%DQ%{Wa+`pCa,[a@~,R[5xV6*>s1sck%O~Bw}+df('7JRMnhC~&fay<B-?g.Hs,_0~dWVZ_^jWALQ8jc~2R/,&;Qk]g?|tE~%%n5Uf]s6z#X#*~%'64fzYRg^]ws~%+1nycu|--/z~$zOokKYIt6%~3K2$_ethA~$7%qr[|g~)N|Fn#~=|r_~z0~'~%~%~%"
def bill4 := pin s 4 w4 r4 d4 kept4 low4
def d5 := cache bill4 s.q wild5
theorem fineAt4 : (List.range (s.q+1)).map (gross (eligible w4) s.q) = kept4 := by decide +kernel
theorem h5 : Saved s 5 w5 d5 :=
  stepSaved cached4 low4 wild5 h4 fineAt4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h5
