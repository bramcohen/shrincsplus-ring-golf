import Uniform2754ChainWarmProofTraceStream32Q16S2
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream32Q16
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached3Grid : Proposal.Grid := eval% Proposal.stageGrid 32 16 1 3914122112914903339345742 3 cached2Grid
def cached3 : Bank := Proposal.retrieve cached3Grid
def r3 := patch s.q (s.rank 3 w3) cached3
def w4 := clip s.late r3
def kept3 : List Nat := eval% b90List "$z[Jx?:vhqO@8P/c7HD=dnmT#~;t}>J$o5Ah`QvB(l'p(|5KvI~hYE+kE'|?yRc&Z(?ria56Jf~O#<mlusjLTpPcT6Q{{ug3|~1[s)?,]v'@$p*}r_g{v8<~%aQr6m+dq@*a$vXNuQYG~D3>^8<0+(+q`8;E[|h~&0Y_*.C9wDUT(1%=7~8BJ/NjXV]n(*y)L~fygXa`iCs#=}E~~~~~~~"
def low3 : List Nat := eval% b90List "4Z/WV=($%#wZ7o~5sSh?|b8X{Cu#u~0tE]+'LykM/,V_~.:NH[W&NK%pJs?~,Wvx;Yb7UIR'#J~(u{/k]lL2hMLn^~'Ao3@W85aR+&Xc~%KO]_=KSo$Vd9Y~4dC%4o|AEvjYu~*2C^`''<1WeY~~~~~~~"
def wild4 : List Nat := eval% b90List "%qVGOF[L}V3:|NWzo{~hv$,t_$jrP>u((?D|~'*bed1X&1kkN5LUaC~7v8nteGv,]}[(b#=~%[owt<rtpCTmKw<y~BKFj|3r]l%&')._~%t,'|Zz3eafNQNd~6l5Wj}B$gBr(6?~su0CmtH(*QQMM~$]Y%VE%/xY>e:~$N4T/Taa(.#.~+5pTdfaEQ=~F*RKw1^Q~$1^q|cp~%Eko:~&$(~&"
def bill3 := pin s 3 w3 r3 d3 kept3 low3
def d4 := cache bill3 s.q wild4
theorem fineAt3 : (List.range (s.q+1)).map (gross (eligible w3) s.q) = kept3 := by decide +kernel
theorem h4 : Saved s 4 w4 d4 :=
  stepSaved cached3 low3 wild4 h3 fineAt3 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h4
