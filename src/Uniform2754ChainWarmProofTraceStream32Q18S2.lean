import Uniform2754ChainWarmProofTraceStream32Q18S1
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream32Q18
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached2Grid : Proposal.Grid := eval% Proposal.stageGrid 32 18 1 9900206370836513681627255 2 cached1Grid
def cached2 : Bank := Proposal.retrieve cached2Grid
def r2 := patch s.q (s.rank 2 w2) cached2
def w3 := clip s.late r2
def kept2 : List Nat := eval% b90List "CK_@VV[dhq7s*3xiv[Mn;Y<Z*u~'<ll*aP?rVO@:c)akVJt`5=k@/~08nSw{;f4q?eyEos/K7><5DJ/~+J8_FCdd3@g<0(pDnM2ugK5c~%yiuWkP'.K;'aBtWFFNGMIk~_%U,Jja9'j}(x<ZVzsWgH~+widAt%|a;s'QpJ&0Kq8~$$+Mh0VAY3U#.j+5H,P~*i+0/eswy3uG0'+j*~Onw[ro>Y]n@DeTZ~~~~~~~~~"
def low2 : List Nat := eval% b90List "Hp}c#<0r#R5`$m~KEHs4)*Vuj6i;*~IyVuh)@F/`n$/y~G^nBtu`>8OEuSj~9S(vZ>svC@k_;4~:v#Ez8OeDF&=.J~0Gc0B`:oVdPM]e~+FFi<y%m{itf6f~('4)sdH}xJvl$t~Bn(f)IS_6Ux1:~~~~~~~~~"
def wild3 : List Nat := eval% b90List "EC:9%@HaeFz;c0%Svbs~2QIJ&i^?|7>{F&OV?FW~$G$mVP5,99TPI$XVB>v~0::b}AW|jU&3&Vfh^+~$r:S)[ECz<BWD_0d]i~9kK_y[;qAbV|]ptSk~%&RS}r{qjMW''Uxyw~/hPAakoKnkIe;9FN~PoIVRjUm6q47Ubg~$/HoT=Y:/41RlOm~$){=;T10wX^5y(~*t^NTx<,$W(9~QEkPPV_LSl~%<^UC#.KZ~*g>LUFK~7GeBU~Ehc~J~%"
def bill2 := pin s 2 w2 r2 d2 kept2 low2
def d3 := cache bill2 s.q wild3
theorem fineAt2 : (List.range (s.q+1)).map (gross (eligible w2) s.q) = kept2 := by decide +kernel
theorem h3 : Saved s 3 w3 d3 :=
  stepSaved cached2 low2 wild3 h2 fineAt2 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h3
