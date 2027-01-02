import Uniform2754ChainWarmProofTraceStream64Q17S2
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream64Q17
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached3Grid : Proposal.Grid := eval% Proposal.stageGrid 64 17 1 187294221244038542761253051 3 cached2Grid
def cached3 : Bank := Proposal.retrieve cached3Grid
def r3 := patch s.q (s.rank 3 w3) cached3
def w4 := clip s.late r3
def kept3 : List Nat := eval% b90List "ZPCOLdr)m__yx&(CZ0i'@/#`~*W%1n{%H|nJ|{E&^{yp@=BnY~9avM?bEJCG;?;Hn`=*M6,4|~2CmGC=`Eu5ZOKxPQ2O<N`V~'j'c?E4n>><e%[+C.AY1R~}E]6y3iX(})+jWKnc{I~0cJIS<&UrGt&y<hFH?~$A^/t@@k;@Go/`SO3~+k|'IF^Zwl1O0cq~~~~~~~~~"
def low3 : List Nat := eval% b90List "+6>}sl+;/hOkLAM~*sL#0&p*tB:HlbK~+^h+)E=`k3C[2C9~((J&Y]Jo9D>`MP@~(K*grrgH2vx#<>w~%_j&)dznbIZ)gLW~$z_iOx_ly>t|eRY~ao.?*t:Q.>{Qcc~o%[`{tSSu8%u>~'9b=N.9jz]@Q~~~~~~~~"
def wild4 : List Nat := eval% b90List "%<G@#Ox#(Lsc3/b73;~Wzn/mY(}6{QE_jPtn~&%8LlvCNXYYMJ6cIa~1aWn*Dv@)wyowm)i~$kYs^3aN.Gd6]/]t~:]yK|MioySCk3Re~&nzDhFKnTdv.jkR~lYFtjE19S]d'1f~$>#c0Nf}=AU*7/~$)_,m*LaU/5NL~|2,U2EW^q7U~)?uP+.Bg}=~C=m:XvT0~$@*ou4j~&Y=gc~)kh~,~%"
def bill3 := pin s 3 w3 r3 d3 kept3 low3
def d4 := cache bill3 s.q wild4
theorem fineAt3 : (List.range (s.q+1)).map (gross (eligible w3) s.q) = kept3 := by decide +kernel
theorem h4 : Saved s 4 w4 d4 :=
  stepSaved cached3 low3 wild4 h3 fineAt3 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h4
