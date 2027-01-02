import Uniform2754ChainWarmProofTraceStream16Q12S1
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream16Q12
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached2Grid : Proposal.Grid := eval% Proposal.stageGrid 16 12 1 590516952251468455727555 2 cached1Grid
def cached2 : Bank := Proposal.retrieve cached2Grid
def r2 := patch s.q (s.rank 2 w2) cached2
def w3 := clip s.late r2
def kept2 : List Nat := eval% b90List "Fn20EPLt7f&P:7?<Aldmvej%ZT~'6JGs5oFxUM:9pEiCd5;B.{FNN~-vjyD6gdJ)CEna&+_TZU&R=s0~(;0ZJ^l=B`ekYc/?P1BjiYCP~$5X=_,gD/L2:$@d']4jFQzO~1jW2dG[Mgy;zvQ9JGLNQn~$?A.-_pAbn-U`>Xi*U-b~*2j0$WA%,S'M0r;P1'~>&W2j/UbUIePSIw0~h3mHC1)},&na*{~~~"
def low2 : List Nat := eval% b90List "4QOD??$b`Dms~2pmQikJ-3`I@)~*zO,BODyQ]#:m~0kz|dF1#_0I4)~3/=0i%J0mABgi~LA[h6rhn$#I,L~HnvZR68L{m/c'~<|B_;p@H?*SB%~*lzoBFj|*qe-P~$/9LEb>`Xcc99~~~"
def wild3 : List Nat := eval% b90List "1ORcxwk}/Se86bI%nJ~)I2wZc>8e;r<86]J##~X>{DnDVMPM.SDCf'F~(+Uuoqe7,/',SOV'F~j:A-CY(fnhl$$#ne~,6L+w{}&j*;T|CiR~qMuoYswCX*w7p|_~(#S4hF/S}gwdt&<~69Wl}JxyQOq/)n~NwPfInGspiA9G~J{|hIe&3z+8O~r2M;YMm^_V~hD4=Q,HP"
def bill2 := pin s 2 w2 r2 d2 kept2 low2
def d3 := cache bill2 s.q wild3
theorem fineAt2 : (List.range (s.q+1)).map (gross (eligible w2) s.q) = kept2 := by decide +kernel
theorem h3 : Saved s 3 w3 d3 :=
  stepSaved cached2 low2 wild3 h2 fineAt2 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h3
