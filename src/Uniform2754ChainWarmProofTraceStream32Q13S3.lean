import Uniform2754ChainWarmProofTraceStream32Q13S2
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream32Q13
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached3Grid : Proposal.Grid := eval% Proposal.stageGrid 32 13 1 1550109641706555465193274 3 cached2Grid
def cached3 : Bank := Proposal.retrieve cached3Grid
def r3 := patch s.q (s.rank 3 w3) cached3
def w4 := clip s.late r3
def kept3 : List Nat := eval% b90List "iNQc&XfnNFh|/0Eb:]fr0@B/~+jH^`KtKx}8yfN-B1Fkt*+`#~:_R{_T,SsQ$D6P1c7BAIO7e~/IFK#4dC:<3:CVE]H?p%n9~&.w6W7yy.-d.qXxD@#|.A~Mff=6]&=QEe.1D?0LaN~'=_?KKDCL-nXR2Ez,]~>%Qyr:8eXWG;qr|U~$AF<{XF)e1>XE-o~~~~~"
def low3 : List Nat := eval% b90List "'_?>H=*>,>Wk2E~'UuN;]|:/syY|H~&Db<V|z9{*7W$k~%]DbH,8&P]cAIN~%o_coOrz_=r`iK~$k++=n(1:+LgB&~$)Ka-6D+iSWL5>~K#saUu_qrYD,w~%Lnw?:)bIH*H/~<()-IhVlp$k~~~~"
def wild4 : List Nat := eval% b90List ")z(TqB<W5rA}M#pe_~$iYcLkaXjxt@gBd$m~,0W&R8}&<MitxP?:~N>G0*_&9*=%od04~(ls/49hxoZa^I%C~iQO/d'F`:KnLao~*Fq;kLUM&%snw9~pl3dyv4jI`)Gc~'%w)Q)1@/R{RW~&jj}CqkF|Et^~&=xG#</S<g2~,XCrP)=Y6~3]|V;Zk~0(ITQ"
def bill3 := pin s 3 w3 r3 d3 kept3 low3
def d4 := cache bill3 s.q wild4
theorem fineAt3 : (List.range (s.q+1)).map (gross (eligible w3) s.q) = kept3 := by decide +kernel
theorem h4 : Saved s 4 w4 d4 :=
  stepSaved cached3 low3 wild4 h3 fineAt3 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h4
