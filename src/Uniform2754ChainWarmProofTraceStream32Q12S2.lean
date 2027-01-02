import Uniform2754ChainWarmProofTraceStream32Q12S1
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream32Q12
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached2Grid : Proposal.Grid := eval% Proposal.stageGrid 32 12 1 1311519765398628909436819 2 cached1Grid
def cached2 : Bank := Proposal.retrieve cached2Grid
def r2 := patch s.q (s.rank 2 w2) cached2
def w3 := clip s.late r2
def kept2 : List Nat := eval% b90List "/&=xzidA1RONfF5_yL9E_9?Nql~$;Ga|g{'h4MFTOHe8mo}Wws7:b~&3jN`^Od.<cJvo:iA5j5YMGC7~$M/aJYqmKS$6}Kx@.vh7sgR{~@D+KBk#ik<3outG.^/M5rc~&`ee_o|<>H)U=X<3Gb?G}~?Zr|S[=c[:Hw=?L=.|I~$X[<>|xfT>>|'3M0)3~(]N@s_W2SklhRXjG~1@sL:CX'aRE5c6~~~"
def low2 : List Nat := eval% b90List "LT9?&U><;$QcL~Rc,odfS6>h4)+~Z&c#^;Wy6H`/A~jp'.wO1Mp{+AC~$_VChH{o=;1#m^~$xwsTd]dz1B'][~s.MUq:K@WQrX>~d$jAc?Vm</@]k~4I*xu+xxM]3e}~$BO'EcW>U9RQ:~~~"
def wild3 : List Nat := eval% b90List "'G:W6MYei{=$Y4Q?G9~$pX'P,]+gh6GwQ{9U&~2_vG&(]gMaP?eONdt~$CL)dMVFl]h5)/7Q<~6?Kv{qh>QI^*};e8~%GcSTc;0]{2Ot6[5~7{d4i^:?1o6tq*2~$>O?hWK+P]&F)8*~()HA7{b?c_i4a/~00Oq$7UMrB|vM~,|.)VHSkT{&U~7'$++VOy7T~4:yIXw;["
def bill2 := pin s 2 w2 r2 d2 kept2 low2
def d3 := cache bill2 s.q wild3
theorem fineAt2 : (List.range (s.q+1)).map (gross (eligible w2) s.q) = kept2 := by decide +kernel
theorem h3 : Saved s 3 w3 d3 :=
  stepSaved cached2 low2 wild3 h2 fineAt2 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h3
