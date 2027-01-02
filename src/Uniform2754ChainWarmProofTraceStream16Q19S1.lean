import Uniform2754ChainWarmProofTraceStream16Q19S0
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream16Q19
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached1Grid : Proposal.Grid := eval% Proposal.stageGrid 16 19 1 15069632479549591020380023 1 cached0Grid
private def c1 := Proposal.retrieve cached1Grid
def w2 := nextW s 1 w1 c1
private def k1 : List Nat := eval% b90List "2YF2;l>;z5@iS)VGP$kX2?y/R0IQ~%a[Q^U9=2(#^qMz=<wSiF$(ZxezC~*;ySqEsG@tV2N8;bLM<@KQ+wh|#~'V;XSQ1kJh/:4bhfX|%.9Vxqu]~$KgK=tKhkH^,xi,x^N/f&_y8]~=fL5Ppmmh)]Z6Xnf9J0ou,}~&YN(W.4HHQV2AUS3QnncNd~E;MbRQy9JjvPXyQXZ>/I~%^hsSY}90Q}6T1qM_;n~1{)Y[Q/j`U`&@Qkv$~~~~~~~~~~"
private def l1 : List Nat := eval% b90List "3T^'=O9P_kr/p7~7+q73yD8yB|Hce~7mYy_n&KWjKN4?~8XC*k)i[k.c%cZ~?&G?kD>[|BibQ$~:[:fH:fa3xdAuu~5dd;p2TX+ga)4e~0+cyOntuOuY3G&~+J(??ncWcP/_uy~&:gYcoH=#^yht,~~~~~~~~~~"
private def z2 : List Nat := eval% b90List "rqdfY:pZ^;|k+@N<sa7v~nJJV|q%2:g>QFb^8;e}9~Di80Qv^POfJ%dMTX=7[$~,bYZ[:>DDsmZE,h4BX%>~$vBY2'Xv_f|g5>)}Hu,N~;&Pfe#;)tTFuw}qP&]{~%2o|P.<b<L:d^lhPm5?~0RC^;5ixl>n'$V=|nY~SnS]BsP>kA^t{=P/&~$6Aa,6YK`cuml@=FV~$2c)0(8K?kCXIyE'~,OX#1oT|e*oN^i~b`2i//G4?=q,~&Vt7];<U`Se~2J=J(I29{~PfD3/j4~$1j3f?~$pw6~$s~%"
def d2 := nextD s 1 w1 c1 d1 k1 l1 z2
theorem fineAt1 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w1) s.q) = k1 := by decide +kernel
theorem h2 : Saved s 2 w2 d2 := mkH s 1 w1 c1 d1 k1 l1 z2 h1 fineAt1
