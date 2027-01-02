import Uniform2754ChainWarmProofTraceStream16Q15S2
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream16Q15
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached3Grid : Proposal.Grid := eval% Proposal.stageGrid 16 15 1 1615475705646789592847409 3 cached2Grid
def cached3 : Bank := Proposal.retrieve cached3Grid
def r3 := patch s.q (s.rank 3 w3) cached3
def w4 := clip s.late r3
def kept3 : List Nat := eval% b90List "*563v7$zr.mag,que#v*qFJ`F~{hW_8Wb`LOZ]k@WV#I|*sKIX~%fH[v.=LwXIFp2}blO[O@:oU~$bL.7W=)V,Da?qw[r(LMbV)~QyihF*>_mVP38<w[Ru<)t~+^,jET2A&X4sL{t&YZk,~$,B'E9[['ycsh(Fk@Vi~,#hbt5@*;7G9*I]')~Z){%PyYY8*f'f7G~%RY`OC.V6fw*Hh~~~~~~"
def low3 : List Nat := eval% b90List ")bj_l1+;GrJNFG~)R$.;R0(As*t'6~(9Vs@AEthwT.][~&YXIU$Z<b8l8i6~';AdOvi;oL#%?V~%DF2Qfm%KH?1OF~%0bnk|h[xWe;ov~|op6rEFJ|?_'K~3;J{?ZV?l^FJ^~1Ev@]5:m'aRv~~~~~~"
def wild4 : List Nat := eval% b90List "'Mg+8D9Wh@Y#E]d+r7~$53iIR>K/L8P{UO_?F~)G+W>a8n><0GTC?R(~Cr{ScE6;cEHv64%4~'<o{b[,R4&'AnS`b~UX8M7+7UQ`U|2:R~'_A]8Z(04'7;mZ:~?]q__Xu98qW#^/~$?N+^_wAl(Bg#:~%a0e|ikdN/RS:~%E]4(`Md{E+i~/.5;cB/`KK~I9V3W.0f~yfQkxj~$@Djy~oj"
def bill3 := pin s 3 w3 r3 d3 kept3 low3
def d4 := cache bill3 s.q wild4
theorem fineAt3 : (List.range (s.q+1)).map (gross (eligible w3) s.q) = kept3 := by decide +kernel
theorem h4 : Saved s 4 w4 d4 :=
  stepSaved cached3 low3 wild4 h3 fineAt3 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h4
