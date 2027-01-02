import Uniform2754ChainWarmProofTraceStream32Q18S2
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream32Q18
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached3Grid : Proposal.Grid := eval% Proposal.stageGrid 32 18 1 9900206370836513681627255 3 cached2Grid
def cached3 : Bank := Proposal.retrieve cached3Grid
def r3 := patch s.q (s.rank 3 w3) cached3
def w4 := clip s.late r3
def kept3 : List Nat := eval% b90List "%6Bq`,d>@Yxgj.LF,}aBy2Y#=~?Xuk,Apfc+Q1#ia4A+:a*$fF~xm9AX)PL1LZX)v^d{*lGb2Z~`yyv=c{y9u`h0.iaZM7rjN~98qb(;-[^$t^2AM)2ayyy~(,|49HXO99q`}'7?GEaJ~mVac&'6Ya>XmV<bhhK~+_NF@H(fT=izf04Q|~i^^GTQnGK#x^{},~';l}7zbG>@`QWy~~~~~~~~~"
def low3 : List Nat := eval% b90List "CnV7WnsY:_ti$/~GO%5MtzdQ_TcX9~EL6J3[bqiUH_p5~=_FM*oCWOQy_49~:X++o*FQy5auMw~3<cio6PP2y]z+B~/j&5:35H:5^r<@~('b9zb0W|(a*Q,~ug^W*[9dc()k;~DO(I3e-g{9%R~~~~~~~~~"
def wild4 : List Nat := eval% b90List "1)-cY7zI}nS'`ux6gR~&q(-Arss&xB1D{DnY9~8Qp][B$4{yE+pvb7j~$5Ud4{L<ohMGu^e(%~14v(LJp])k%KYxoI~$ox8s3L?[fFJ0[Hs~2^0hnr<J8w,[d04~$(I&|xb:PB8%#[u~'ii=]_4pLBogO/~,,m#Xbox|H`_X~+M`Zb&WC-EIc~cTFfiV_`j$~'1.;F/Ik[~6$,W[i(~f7yK$~$sw'~&E~%~%"
def bill3 := pin s 3 w3 r3 d3 kept3 low3
def d4 := cache bill3 s.q wild4
theorem fineAt3 : (List.range (s.q+1)).map (gross (eligible w3) s.q) = kept3 := by decide +kernel
theorem h4 : Saved s 4 w4 d4 :=
  stepSaved cached3 low3 wild4 h3 fineAt3 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h4
