import Uniform2754ChainWarmProofTraceStream32Q17S1
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream32Q17
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached2Grid : Proposal.Grid := eval% Proposal.stageGrid 32 17 1 6049611941341120408428180 2 cached1Grid
def cached2 : Bank := Proposal.retrieve cached2Grid
def r2 := patch s.q (s.rank 2 w2) cached2
def w3 := clip s.late r2
def kept2 : List Nat := eval% b90List "?%99F+6p_OC$$9ac_/6w';ZFb/~&X.Y|A3?>8w(8_K[?BGs,uCfjP~.(@xNnevPPy<5k*qLCK,Gv.vT~)V,QO6PB$'50?4@J{zh2Z#SW~%1}2OITRp}Qs'Hr^FYH,C=H~KR57dz|>q1_VxhkbiamU,~(],Hq,II*e/I5,izVYKk~X5gWQ,KZ*TXHs4#o1Y~'+sVg9sPhr;1ExW^H~8|tkT)A:Zs{VL;_~~~~~~~~"
def low2 : List Nat := eval% b90List ":oY@[_jtq6F44F~<V*?WHl?j,Hb>I~<R}@XQC;/FaOLS~5/tzv[wZ*Auk|r~3,qm#u017:I+Kr~0_#y+ytU$?#uuN~+o,YHNWbve#Zil~(JZI#tJ%f()M()~&:MT[bk@ZR+@gz~0%wp)+kMk[lfd~~~~~~~~"
def wild3 : List Nat := eval% b90List "2V(1q#2O_wmSo6Uln8y~)?9R^,mD=If'>MhQHTU~Y<}q&5'|P<(:j|`#{D~(6q3LgSDqi,37itw4<~ke;)WnwB|($v8;CBp~,<2[MG,=]}e&+U_)[~r7&B/^S3,Or4g<?G~'}|l@5)i`MR#vF/y~7(R^lq:)vdN}W6T~NW.x6EJK}/nu+#~LLp$R@=%:`U|I~%wYA/fGdPj#Z~2PHX4<YC#9~Z6c3,Npf~$`3%]Ce~&0SxF~&_W~&"
def bill2 := pin s 2 w2 r2 d2 kept2 low2
def d3 := cache bill2 s.q wild3
theorem fineAt2 : (List.range (s.q+1)).map (gross (eligible w2) s.q) = kept2 := by decide +kernel
theorem h3 : Saved s 3 w3 d3 :=
  stepSaved cached2 low2 wild3 h2 fineAt2 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h3
