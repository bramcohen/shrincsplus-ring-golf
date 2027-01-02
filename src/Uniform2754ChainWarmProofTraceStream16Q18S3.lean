import Uniform2754ChainWarmProofTraceStream16Q18S2
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream16Q18
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached3Grid : Proposal.Grid := eval% Proposal.stageGrid 16 18 1 7925875661574088883918455 3 cached2Grid
def cached3 : Bank := Proposal.retrieve cached3Grid
def r3 := patch s.q (s.rank 3 w3) cached3
def w4 := clip s.late r3
def kept3 : List Nat := eval% b90List "-,eS{_kPCe?mBXO)uRD7#1HAF~$MSDD6P6j+Y2s,q&_kYSx>38M~'HX%456C{TAXTOIdA2EZEq7,~&<&sFxG}u4wXBz]bkdG]O7U~$8Q+D/B|5c,b;Ha%y_8v|J~=V:38n(65DPws+[L}t,H~'GpYI%crsmMTzmY8>1=~SNtiO8OE8]xOhyrcq~'P$y)cJX27|2ApR?~=]TeDY;>M&40&?~~~~~~~~~"
def low3 : List Nat := eval% b90List "?kxw:CJWT;=&AD~>Y&-wb__eu@fGc~8tOFg6f>%>g`@O~<s5TEzJSL{R&|*~4rA,XlCxb#oH2A~2T5H=ViP1Qk$Aa~*FCG8/>`iF?H{3~(Jq<h`YC{5pTgi~%@%E)Jk>U(UZiC~$kN,,UQ(jxok*~~~~~~~~~"
def wild4 : List Nat := eval% b90List "a)9Op]E9t651fN7y&e~3|4+X[[k3-mVW;se1-~$)C+__zDx>YwPt$DJ?~(YN':IE/r'>Jgs?)-~g#%ATsGWO`?*Uv>h~+c:;=qB3y`RF6jXZ~m?GI`1wMBoPY1*c~'l4jfO/fi[]0R8W~7VxFSdT/#u^]ps~N%,6Sm17f*46l~J|JomQsY*6;x~&A<-([()j,W~6`I&@|z,N~$#,:?])U~&OC,K`~+{b^~3&~%~%"
def bill3 := pin s 3 w3 r3 d3 kept3 low3
def d4 := cache bill3 s.q wild4
theorem fineAt3 : (List.range (s.q+1)).map (gross (eligible w3) s.q) = kept3 := by decide +kernel
theorem h4 : Saved s 4 w4 d4 :=
  stepSaved cached3 low3 wild4 h3 fineAt3 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h4
