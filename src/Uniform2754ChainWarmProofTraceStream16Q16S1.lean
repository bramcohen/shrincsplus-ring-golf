import Uniform2754ChainWarmProofTraceStream16Q16S0
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream16Q16
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached1Grid : Proposal.Grid := eval% Proposal.stageGrid 16 16 1 2586557984927882803661983 1 cached0Grid
def cached1 : Bank := Proposal.retrieve cached1Grid
def r1 := patch s.q (s.rank 1 w1) cached1
def w2 := clip s.late r1
def kept1 : List Nat := eval% b90List ".1C0FQW*=0y0uk0iL|I1TnE.s;Jr~$h4LVLUbWZo^%/=Qkh8NItS4}2wS~'MaLJRS:TnfolDiUNR`D9|YDF`y~%F:,T0hVGpNhW71x>.KP$;x?uk~[[uRGF%?%+cNdCcv>=2wz/F:~,#D|nr1S$'md4>TA.6.^RU`~}u#14)|7)j5]&<DSK5I$6~*183|u*/#|@nys=Kqj4:~J:2iE?|A}O:EhrufD*~$aj9YGs3bMrGzvO<_~~~~~~~"
def low1 : List Nat := eval% b90List "y6|E;7.,8qret~t(g`Y*so'hiUE~$0o7><YZMgP5>H~$@pr{sa6@jtxn6~$2k/rkGoNC.B4,~$K?`O}sL_wwNMC~$fc&6'5p11X%wU~$cGLpMw7x_1VHB~y?RrvmB<fb<Ru~?FZbdb'>lsiG#~~~~~~~"
def wild2 : List Nat := eval% b90List ")m[sTYfQTGW=+OO(DSl{~)?|#vA]yM9<q#(izD+ne~%in#{._nJFFS'l#5,}BU~meEkV07A>j?c0aW}Pgy~2B1]M?Vqzeb.li'7L38~$xGbE/,T1xnt2utCUxo~45S;a>N,btb{]<[wL/~$'N`;^LTK.=QTD[pW7~'#:rh7=WB6`exqKds~+x9vL(LT3y8yY}`i~+Ng{NJAG3I2[^d?~Rk2Lg+_u>([z8~%2rA*YNbR=<i~)N,Go8D)n>~1:$VE$DM~4](*lZ~,`#F"
def bill1 := pin s 1 w1 r1 d1 kept1 low1
def d2 := cache bill1 s.q wild2
theorem fineAt1 : (List.range (s.q+1)).map (gross (eligible w1) s.q) = kept1 := by decide +kernel
theorem h2 : Saved s 2 w2 d2 :=
  stepSaved cached1 low1 wild2 h1 fineAt1 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h2
