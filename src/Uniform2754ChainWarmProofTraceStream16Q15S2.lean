import Uniform2754ChainWarmProofTraceStream16Q15S1
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream16Q15
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached2Grid : Proposal.Grid := eval% Proposal.stageGrid 16 15 1 1615475705646789592847409 2 cached1Grid
def cached2 : Bank := Proposal.retrieve cached2Grid
def r2 := patch s.q (s.rank 2 w2) cached2
def w3 := clip s.late r2
def kept2 : List Nat := eval% b90List "dO%3?(9MKSVqYuxe`ZiC[Bte,F~+>7s_a/w+h<8)D`#pC)/vdoc(?~9}F9(6/ZSDMi%O:3R>+2p3A4j~0tyoCoyAo?9DC'}*ofN`E#r@~'183xNfuN}mRN:1s2{UO*`n~i&^q.58xQisJtw9dT`iDu~+`Es1vu5O;/_;XPTw+lc~j=l90'N^&eOTS<MyHw~'`,1pV`3%Z8AplYR?~7)#eY/qh>vz_gSh~~~~~~"
def low2 : List Nat := eval% b90List "(6BEy?Z7|AHG/Z~(?<J.CtQ|5`|(F~'(?^G>x_@>P-Y_~%{Y'%xL.xqqvn%~&j>2nk6iFIyA-F~%YP@reU.@Xg<h1~$T>44S={?Va@(9~$$Dp^,7MEKFqd,~[>[+G=]SK/m&$~*BA^kD&j}.gqQ~~~~~~"
def wild3 : List Nat := eval% b90List "*<TX[VJN?$ThudVv-E`~&;VleMPr@6LV[{clQ2P~?8%Cg>R=bCS;OWa',z~%l2dz4>GOX%=)_{o.I~Ii8(&/E[]dtvE=SJ/~(*itX%X>WnpY%slQ;~Ml>MFUNx$<i=agM-~%i0_H@wCTD;]>$gg~-]YHJ_}gt^xc`8U~:{02)<SNPPgRG2~9g+yFZ*k9G4RR~$5R6Ex5'vq/s~'.5X^OuBR2~,W3k(W'I~0T-o,,~+li<"
def bill2 := pin s 2 w2 r2 d2 kept2 low2
def d3 := cache bill2 s.q wild3
theorem fineAt2 : (List.range (s.q+1)).map (gross (eligible w2) s.q) = kept2 := by decide +kernel
theorem h3 : Saved s 3 w3 d3 :=
  stepSaved cached2 low2 wild3 h2 fineAt2 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h3
