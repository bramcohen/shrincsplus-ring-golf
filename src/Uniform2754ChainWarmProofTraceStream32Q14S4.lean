import Uniform2754ChainWarmProofTraceStream32Q14S3
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream32Q14
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached4Grid : Proposal.Grid := eval% Proposal.stageGrid 32 14 1 1973034496424497208821206 4 cached3Grid
def cached4 : Bank := Proposal.retrieve cached4Grid
def r4 := patch s.q (s.rank 4 w4) cached4
def w5 := clip s.late r4
def kept4 : List Nat := eval% b90List "*FUm&6U>u8k>H;wPMT`=q1M~z^Eo{W?|b6yJh:}eo)/b;e~%^%PI6F;ZxVBQ5#>SC'Lr_~$LQu79DV;nLuN/:Q'Uu>e~F:hiPP;7Wi(8}]QE:Zp~(gM$?0(O]/(v@iq3BW~[`C{ft3,U7-P'x]w~'E+esx2Bb-)<,b^~1YVSifMNwJ8@u~~~~~~"
def low4 : List Nat := eval% b90List "(qwsUe${lepC]$~*%[MVsqw`L=W}P~(X.flULf`Vpe5y~&)/u:Ax`c1tyuG~&7jPw$'sR}Rgi?~$sSp6S%BqPmP7t~nP|&IT|/3mPps~0Y-Eq`WU$q9,|~$un?O7tdjUz(~)p64*<@ds<~~~~~"
def wild5 : List Nat := eval% b90List "(lV?^}>o3^^Sm[d8~$7xzp^J'z(t9F^w9~(D('yAWRP<MYZ_G~6HV#P=*WC*]E^_~('x9S6'=p?:Zy4~%-bPpn6kCv>ud:~pNnrbtJi5H:?G~0eZI}'Txp'gdo~%F|DgWjNcSr;~$2tc;FyB12X~$&iSk1y#`S~'#9CL5qL~-@[Poo~3*:4~.K"
def bill4 := pin s 4 w4 r4 d4 kept4 low4
def d5 := cache bill4 s.q wild5
theorem fineAt4 : (List.range (s.q+1)).map (gross (eligible w4) s.q) = kept4 := by decide +kernel
theorem h5 : Saved s 5 w5 d5 :=
  stepSaved cached4 low4 wild5 h4 fineAt4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h5
