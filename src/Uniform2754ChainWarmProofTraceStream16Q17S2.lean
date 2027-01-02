import Uniform2754ChainWarmProofTraceStream16Q17S1
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream16Q17
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached2Grid : Proposal.Grid := eval% Proposal.stageGrid 16 17 1 4400205352908925007059617 2 cached1Grid
def cached2 : Bank := Proposal.retrieve cached2Grid
def r2 := patch s.q (s.rank 2 w2) cached2
def w3 := clip s.late r2
def kept2 : List Nat := eval% b90List "$B:oZ%Tj<M8(uB8Lq_.7eXf_h75~43kwLbAkDGt0beVg)sc206_?j;~R+Zon<Pwp+WK|2`YWsO=fnTBQ~C,b{le:zvul?'Ez?+&*@0YLS~.Z(eMH.cN:mo_?N;[Fk(iY;~%;lUBDixefYY^[N+5mVx4^~ArgVV)=ai#p](0_FkV@m~&8oyN)m>X.mE@?5@`iO~;P?3`CD_$72qeBk(T~$Gv3l*cnZ_:@.>8H~~~~~~~~"
def low2 : List Nat := eval% b90List "2S&z7$bzPT_xtv~2j(}>Yup&:I8Fe~2P+9}:<G,AcjFh~3#hZon4tj75#LX~/OOV2'<#LFqda)~+`c|7SVw(;8MR{~(f6Nc#ZX}*zUnX~'ha@dI/6sZEoVb~$QH5@Vl}:aPxHI~HzOMygx/M1FqC~~~~~~~~"
def wild3 : List Nat := eval% b90List "`Exl#/|K[|]|%>sd%Qp~>s<eKp,JoIL41dl'jFC~%]iS36k`E|X5)yt&;pp~;ljy[g#a<bG/*VKFyw~&`4MOV7oP>WO<;@(SX~Nk9hWN3_%sy3Sf{Wc~'#<zfU&hg+O2jtBAL~;(VnSBn6b+L|oV^*~|hQW87Byc7k>`vj~%6(d.l;I6c#q,<{~%+P'O{p#]g<19l~1R1iE_E?tXWh~h'5>7<T8PP~%n*:<@;`.~*eCpkj}~2XpT(~5%.~/"
def bill2 := pin s 2 w2 r2 d2 kept2 low2
def d3 := cache bill2 s.q wild3
theorem fineAt2 : (List.range (s.q+1)).map (gross (eligible w2) s.q) = kept2 := by decide +kernel
theorem h3 : Saved s 3 w3 d3 :=
  stepSaved cached2 low2 wild3 h2 fineAt2 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h3
