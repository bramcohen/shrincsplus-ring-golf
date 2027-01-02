import Uniform2754ChainWarmProofTraceStream64Q18S1
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream64Q18
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached2Grid : Proposal.Grid := eval% Proposal.stageGrid 64 18 16 303546076560533031818327804 2 cached1Grid
def cached2 : Bank := Proposal.retrieve cached2Grid
def r2 := patch s.q (s.rank 2 w2) cached2
def w3 := clip s.late r2
def kept2 : List Nat := eval% b90List "+3W5Kt%iyFUX3]9d,J3v@qQdfW~$+_D:PlHZh*Kb}VsjArz(1/#V5~&,ZR%pN$Cx$Xs*9nSGv@LgC1Q~%+zp>fY':}mfiPeHX'}h6{7Q~e14Pi#Wome]q,3MI|Z}vz2~1rJuX,Ht1:A`J4MVd}:5M~%*zx$`bCz'kEj,+wR2E2~8]UK7o7R?f[CV9B8r>~$fx5&k+L1B>qxum>@~,KxVP|L}y}WMmEM~~~~~~~~~"
def low2 : List Nat := eval% b90List "1/&yo@)N*H)#[LR~0Z/Gc}dRVO=)sV}~0w=hKjI'[ZY1_py~1$TN+P`J{GyDNXr~)opU>Ft)&'3ldT1~*O)Cad<*B=/]^)5~&Y>^'$VZ7TBD2GI~%h(*XkD&S<1r@Qx~|#x;,[1<%cC=w&~$2dR0si7=8Q?oj~~~~~~~~~"
def wild3 : List Nat := eval% b90List "17Mj1mgijw@TOEwurzq~'odWg407(lgjue@%Nn4~HF,h3RU(AD(RV*aeku~&4[AY)]phrB(sp``DF~N240#}p1YI?,PG1FM~(R/rTX=}3.?MJQ2rQ~R#3ZVQP4yDIdWri$~&#f;}Vx}A/w^KdAF~0@DYRO]r/hQz#mR~>QbQNyrb;8/nRM~<?`jJ0+85Vs6A~$}oGo6$N(q&x~/N>?ypZOjN~W5`kD7HB~$y}n*nB~'tOoX~+Q1~/~%"
def bill2 := pin s 2 w2 r2 d2 kept2 low2
def d3 := cache bill2 s.q wild3
theorem fineAt2 : (List.range (s.q+1)).map (gross (eligible w2) s.q) = kept2 := by decide +kernel
theorem h3 : Saved s 3 w3 d3 :=
  stepSaved cached2 low2 wild3 h2 fineAt2 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h3
