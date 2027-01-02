import Uniform2754ChainWarmProofTraceStream64Q17S1
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream64Q17
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached2Grid : Proposal.Grid := eval% Proposal.stageGrid 64 17 1 187294221244038542761253051 2 cached1Grid
def cached2 : Bank := Proposal.retrieve cached2Grid
def r2 := patch s.q (s.rank 2 w2) cached2
def w3 := clip s.late r2
def kept2 : List Nat := eval% b90List "(@U=<5/p+04st:`aMo_;$bNkJ*~bdAMkq9wDNI#K'X^N{pThR7f1~$z6<AQK+cr1gM<fHBsnKjL/FL~$;#hOGX0ZUPQI+#2IUtsu/=h~H-1pL*1#V0X4DF>y]8nHnm~*UZ}4;)S((BN:gvD0^2`y~$(|0Ip7|}bs3nG>XUCY{~,tVp@Cv/%%>F93EFkv~i76;j3/Zw<LKqB8O~&l|O/21eh6F{sNw~~~~~~~~"
def low2 : List Nat := eval% b90List "*4CDL@)BHRxNY)U~*GZB[{8V]96*g;e~)s<30yC]4O[jT72~(jo[?B%@^]R)oDY~&m`.MZw(Et}M/dj~&2z?xMHoQ{mNs$9~%Jb/.N<To6fP<@b~$&2q:nHp#{CMv03~O{%q7AHs'k/4n]~M7V)p)H(3{C0H~~~~~~~~"
def wild3 : List Nat := eval% b90List "'fabrL?:{8/u9%zE6;Q~$dxJLEclJ):A}+qU/4L~/wYKa0SKg0vRLC*)i%~$-zWp=^hD/)r$^0FNY~2$bK_E_{=]4F7siX1~$z|kw0]/5t@up}|0]~3WfDC(^.{a{p.v+d~$*S:V$%%+$):?hDN~'[Gd*D==zrdBI]R~,j9K'B)^+?sVqt~+{x=25{qQUG5T~_)f%T+sq,5>~&?qINRlR>k~/a[*nPp:~FHze+4~h;ri~u:~%"
def bill2 := pin s 2 w2 r2 d2 kept2 low2
def d3 := cache bill2 s.q wild3
theorem fineAt2 : (List.range (s.q+1)).map (gross (eligible w2) s.q) = kept2 := by decide +kernel
theorem h3 : Saved s 3 w3 d3 :=
  stepSaved cached2 low2 wild3 h2 fineAt2 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h3
